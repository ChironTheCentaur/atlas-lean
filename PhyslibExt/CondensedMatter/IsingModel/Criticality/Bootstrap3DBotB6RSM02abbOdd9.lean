/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 9 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od9_0 :
    b6rsm_02abb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_1 :
    b6rsm_02abb_odBoxOk 9
      ⟨161, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_2 :
    b6rsm_02abb_odBoxOk 9
      ⟨163, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_3 :
    b6rsm_02abb_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_4 :
    b6rsm_02abb_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_5 :
    b6rsm_02abb_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_6 :
    b6rsm_02abb_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_7 :
    b6rsm_02abb_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_8 :
    b6rsm_02abb_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_9 :
    b6rsm_02abb_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_10 :
    b6rsm_02abb_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_11 :
    b6rsm_02abb_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_12 :
    b6rsm_02abb_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_13 :
    b6rsm_02abb_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_14 :
    b6rsm_02abb_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_15 :
    b6rsm_02abb_odBoxOk 9
      ⟨172, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_16 :
    b6rsm_02abb_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_17 :
    b6rsm_02abb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_18 :
    b6rsm_02abb_odBoxOk 9
      ⟨175, 177, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_19 :
    b6rsm_02abb_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_20 :
    b6rsm_02abb_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_21 :
    b6rsm_02abb_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_22 :
    b6rsm_02abb_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_23 :
    b6rsm_02abb_odBoxOk 9
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_24 :
    b6rsm_02abb_odBoxOk 9
      ⟨189, 193, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_25 :
    b6rsm_02abb_odBoxOk 9
      ⟨193, 197, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_26 :
    b6rsm_02abb_odBoxOk 9
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_27 :
    b6rsm_02abb_odBoxOk 9
      ⟨201, 205, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_28 :
    b6rsm_02abb_odBoxOk 9
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_29 :
    b6rsm_02abb_odBoxOk 9
      ⟨209, 217, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_30 :
    b6rsm_02abb_odBoxOk 9
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_31 :
    b6rsm_02abb_odBoxOk 9
      ⟨225, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_32 :
    b6rsm_02abb_odBoxOk 9
      ⟨233, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_33 :
    b6rsm_02abb_odBoxOk 9
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_34 :
    b6rsm_02abb_odBoxOk 9
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_35 :
    b6rsm_02abb_odBoxOk 9
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_36 :
    b6rsm_02abb_odBoxOk 9
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_37 :
    b6rsm_02abb_odBoxOk 9
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_38 :
    b6rsm_02abb_odBoxOk 9
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_39 :
    b6rsm_02abb_odBoxOk 9
      ⟨289, 305, 16, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_40 :
    b6rsm_02abb_odBoxOk 9
      ⟨305, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_41 :
    b6rsm_02abb_odBoxOk 9
      ⟨321, 337, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_42 :
    b6rsm_02abb_odBoxOk 9
      ⟨337, 353, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_43 :
    b6rsm_02abb_odBoxOk 9
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_44 :
    b6rsm_02abb_odBoxOk 9
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_45 :
    b6rsm_02abb_odBoxOk 9
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_46 :
    b6rsm_02abb_odBoxOk 9
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_47 :
    b6rsm_02abb_odBoxOk 9
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_48 :
    b6rsm_02abb_odBoxOk 9
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_49 :
    b6rsm_02abb_odBoxOk 9
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_50 :
    b6rsm_02abb_odBoxOk 9
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_51 :
    b6rsm_02abb_odBoxOk 9
      ⟨481, 513, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_52 :
    b6rsm_02abb_odBoxOk 9
      ⟨513, 545, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_53 :
    b6rsm_02abb_odBoxOk 9
      ⟨545, 577, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_54 :
    b6rsm_02abb_odBoxOk 9
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_55 :
    b6rsm_02abb_odBoxOk 9
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_56 :
    b6rsm_02abb_odBoxOk 9
      ⟨641, 673, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_57 :
    b6rsm_02abb_odBoxOk 9
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_58 :
    b6rsm_02abb_odBoxOk 9
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od9_59 :
    b6rsm_02abb_odBoxOk 9
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 9
      48 1 10 1 b6rsm_02abb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od9_59 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6rsm_02abb_od10_0 :
    b6rsm_02abb_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_1 :
    b6rsm_02abb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_2 :
    b6rsm_02abb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_3 :
    b6rsm_02abb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_4 :
    b6rsm_02abb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_5 :
    b6rsm_02abb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_6 :
    b6rsm_02abb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_7 :
    b6rsm_02abb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_8 :
    b6rsm_02abb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_9 :
    b6rsm_02abb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_10 :
    b6rsm_02abb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_11 :
    b6rsm_02abb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_12 :
    b6rsm_02abb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_13 :
    b6rsm_02abb_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_14 :
    b6rsm_02abb_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_15 :
    b6rsm_02abb_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_16 :
    b6rsm_02abb_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_17 :
    b6rsm_02abb_odBoxOk 10
      ⟨106, 107, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_18 :
    b6rsm_02abb_odBoxOk 10
      ⟨107, 108, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_19 :
    b6rsm_02abb_odBoxOk 10
      ⟨108, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_20 :
    b6rsm_02abb_odBoxOk 10
      ⟨109, 110, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_21 :
    b6rsm_02abb_odBoxOk 10
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_22 :
    b6rsm_02abb_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_23 :
    b6rsm_02abb_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_24 :
    b6rsm_02abb_odBoxOk 10
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_25 :
    b6rsm_02abb_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_26 :
    b6rsm_02abb_odBoxOk 10
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_27 :
    b6rsm_02abb_odBoxOk 10
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_28 :
    b6rsm_02abb_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_29 :
    b6rsm_02abb_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_30 :
    b6rsm_02abb_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_31 :
    b6rsm_02abb_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_32 :
    b6rsm_02abb_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_33 :
    b6rsm_02abb_odBoxOk 10
      ⟨67, 69, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_34 :
    b6rsm_02abb_odBoxOk 10
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_35 :
    b6rsm_02abb_odBoxOk 10
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_36 :
    b6rsm_02abb_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_37 :
    b6rsm_02abb_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_38 :
    b6rsm_02abb_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_39 :
    b6rsm_02abb_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_40 :
    b6rsm_02abb_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_41 :
    b6rsm_02abb_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_42 :
    b6rsm_02abb_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_43 :
    b6rsm_02abb_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_44 :
    b6rsm_02abb_odBoxOk 10
      ⟨89, 91, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_45 :
    b6rsm_02abb_odBoxOk 10
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_46 :
    b6rsm_02abb_odBoxOk 10
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_47 :
    b6rsm_02abb_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_48 :
    b6rsm_02abb_odBoxOk 10
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_49 :
    b6rsm_02abb_odBoxOk 10
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_50 :
    b6rsm_02abb_odBoxOk 10
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_51 :
    b6rsm_02abb_odBoxOk 10
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_52 :
    b6rsm_02abb_odBoxOk 10
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_53 :
    b6rsm_02abb_odBoxOk 10
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_54 :
    b6rsm_02abb_odBoxOk 10
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_55 :
    b6rsm_02abb_odBoxOk 10
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_56 :
    b6rsm_02abb_odBoxOk 10
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_57 :
    b6rsm_02abb_odBoxOk 10
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_58 :
    b6rsm_02abb_odBoxOk 10
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_59 :
    b6rsm_02abb_odBoxOk 10
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_60 :
    b6rsm_02abb_odBoxOk 10
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_61 :
    b6rsm_02abb_odBoxOk 10
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_62 :
    b6rsm_02abb_odBoxOk 10
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_63 :
    b6rsm_02abb_odBoxOk 10
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od10_64 :
    b6rsm_02abb_odBoxOk 10
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 10
      48 1 11 1 b6rsm_02abb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od10_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
