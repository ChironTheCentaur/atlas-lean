/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S100Core

/-!
# Mixed Odd Chunk 12 for `[0.517,0.5177]x[1.392,1.3925]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..26]` for `b6s1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_00_od16_0 :
    b6s1_00_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_1 :
    b6s1_00_odBoxOk 16
      ⟨69, 70, 4, 31, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_2 :
    b6s1_00_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_3 :
    b6s1_00_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_4 :
    b6s1_00_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_5 :
    b6s1_00_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_6 :
    b6s1_00_odBoxOk 16
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_7 :
    b6s1_00_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_8 :
    b6s1_00_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_9 :
    b6s1_00_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_10 :
    b6s1_00_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_11 :
    b6s1_00_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_12 :
    b6s1_00_odBoxOk 16
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_13 :
    b6s1_00_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_14 :
    b6s1_00_odBoxOk 16
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_15 :
    b6s1_00_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_16 :
    b6s1_00_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_17 :
    b6s1_00_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_18 :
    b6s1_00_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_19 :
    b6s1_00_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_20 :
    b6s1_00_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_21 :
    b6s1_00_odBoxOk 16
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_22 :
    b6s1_00_odBoxOk 16
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_23 :
    b6s1_00_odBoxOk 16
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_24 :
    b6s1_00_odBoxOk 16
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_25 :
    b6s1_00_odBoxOk 16
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_26 :
    b6s1_00_odBoxOk 16
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_27 :
    b6s1_00_odBoxOk 16
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_28 :
    b6s1_00_odBoxOk 16
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od16_29 :
    b6s1_00_odBoxOk 16
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 16
      48 1 17 1 b6s1_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od16_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od17_0 :
    b6s1_00_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_1 :
    b6s1_00_odBoxOk 17
      ⟨73, 74, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_2 :
    b6s1_00_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_3 :
    b6s1_00_odBoxOk 17
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_4 :
    b6s1_00_odBoxOk 17
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_5 :
    b6s1_00_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_6 :
    b6s1_00_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_7 :
    b6s1_00_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_8 :
    b6s1_00_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_9 :
    b6s1_00_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_10 :
    b6s1_00_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_11 :
    b6s1_00_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_12 :
    b6s1_00_odBoxOk 17
      ⟨23, 24, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_13 :
    b6s1_00_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_14 :
    b6s1_00_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_15 :
    b6s1_00_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_16 :
    b6s1_00_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_17 :
    b6s1_00_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_18 :
    b6s1_00_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_19 :
    b6s1_00_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_20 :
    b6s1_00_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_21 :
    b6s1_00_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_22 :
    b6s1_00_odBoxOk 17
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_23 :
    b6s1_00_odBoxOk 17
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_24 :
    b6s1_00_odBoxOk 17
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_25 :
    b6s1_00_odBoxOk 17
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_26 :
    b6s1_00_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_27 :
    b6s1_00_odBoxOk 17
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_28 :
    b6s1_00_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od17_29 :
    b6s1_00_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 17
      48 1 18 1 b6s1_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od17_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od18_0 :
    b6s1_00_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_1 :
    b6s1_00_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_2 :
    b6s1_00_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_3 :
    b6s1_00_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_4 :
    b6s1_00_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_5 :
    b6s1_00_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_6 :
    b6s1_00_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_7 :
    b6s1_00_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_8 :
    b6s1_00_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_9 :
    b6s1_00_odBoxOk 18
      ⟨91, 95, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_10 :
    b6s1_00_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_11 :
    b6s1_00_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_12 :
    b6s1_00_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_13 :
    b6s1_00_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_14 :
    b6s1_00_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_15 :
    b6s1_00_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_16 :
    b6s1_00_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_17 :
    b6s1_00_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_18 :
    b6s1_00_odBoxOk 18
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_19 :
    b6s1_00_odBoxOk 18
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_20 :
    b6s1_00_odBoxOk 18
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_21 :
    b6s1_00_odBoxOk 18
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_22 :
    b6s1_00_odBoxOk 18
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_23 :
    b6s1_00_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_24 :
    b6s1_00_odBoxOk 18
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_25 :
    b6s1_00_odBoxOk 18
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od18_26 :
    b6s1_00_odBoxOk 18
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 18
      48 1 19 1 b6s1_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od18_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od19_0 :
    b6s1_00_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_1 :
    b6s1_00_odBoxOk 19
      ⟨81, 83, 4, 28, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_2 :
    b6s1_00_odBoxOk 19
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_3 :
    b6s1_00_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_4 :
    b6s1_00_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_5 :
    b6s1_00_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_6 :
    b6s1_00_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_7 :
    b6s1_00_odBoxOk 19
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_8 :
    b6s1_00_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_9 :
    b6s1_00_odBoxOk 19
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_10 :
    b6s1_00_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_11 :
    b6s1_00_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_12 :
    b6s1_00_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_13 :
    b6s1_00_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_14 :
    b6s1_00_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_15 :
    b6s1_00_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_16 :
    b6s1_00_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_17 :
    b6s1_00_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_18 :
    b6s1_00_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_19 :
    b6s1_00_odBoxOk 19
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_20 :
    b6s1_00_odBoxOk 19
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_21 :
    b6s1_00_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_22 :
    b6s1_00_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_23 :
    b6s1_00_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_24 :
    b6s1_00_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od19_25 :
    b6s1_00_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 19
      48 1 20 1 b6s1_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od19_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od20_0 :
    b6s1_00_odBoxOk 20
      ⟨42, 43, 2, 27, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_1 :
    b6s1_00_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_2 :
    b6s1_00_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_3 :
    b6s1_00_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_4 :
    b6s1_00_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_5 :
    b6s1_00_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_6 :
    b6s1_00_odBoxOk 20
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_7 :
    b6s1_00_odBoxOk 20
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_8 :
    b6s1_00_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_9 :
    b6s1_00_odBoxOk 20
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_10 :
    b6s1_00_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_11 :
    b6s1_00_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_12 :
    b6s1_00_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_13 :
    b6s1_00_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_14 :
    b6s1_00_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_15 :
    b6s1_00_odBoxOk 20
      ⟨131, 139, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_16 :
    b6s1_00_odBoxOk 20
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_17 :
    b6s1_00_odBoxOk 20
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_18 :
    b6s1_00_odBoxOk 20
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_19 :
    b6s1_00_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_20 :
    b6s1_00_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_21 :
    b6s1_00_odBoxOk 20
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od20_22 :
    b6s1_00_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 20
      48 1 21 1 b6s1_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od20_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od21_0 :
    b6s1_00_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_1 :
    b6s1_00_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_2 :
    b6s1_00_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_3 :
    b6s1_00_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_4 :
    b6s1_00_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_5 :
    b6s1_00_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_6 :
    b6s1_00_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_7 :
    b6s1_00_odBoxOk 21
      ⟨101, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_8 :
    b6s1_00_odBoxOk 21
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_9 :
    b6s1_00_odBoxOk 21
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_10 :
    b6s1_00_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_11 :
    b6s1_00_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_12 :
    b6s1_00_odBoxOk 21
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_13 :
    b6s1_00_odBoxOk 21
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_14 :
    b6s1_00_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_15 :
    b6s1_00_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_16 :
    b6s1_00_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_17 :
    b6s1_00_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_18 :
    b6s1_00_odBoxOk 21
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_19 :
    b6s1_00_odBoxOk 21
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_20 :
    b6s1_00_odBoxOk 21
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_21 :
    b6s1_00_odBoxOk 21
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_22 :
    b6s1_00_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od21_23 :
    b6s1_00_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 21
      48 1 22 1 b6s1_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od21_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od22_0 :
    b6s1_00_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_1 :
    b6s1_00_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_2 :
    b6s1_00_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_3 :
    b6s1_00_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_4 :
    b6s1_00_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_5 :
    b6s1_00_odBoxOk 22
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_6 :
    b6s1_00_odBoxOk 22
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_7 :
    b6s1_00_odBoxOk 22
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_8 :
    b6s1_00_odBoxOk 22
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_9 :
    b6s1_00_odBoxOk 22
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_10 :
    b6s1_00_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_11 :
    b6s1_00_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_12 :
    b6s1_00_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_13 :
    b6s1_00_odBoxOk 22
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_14 :
    b6s1_00_odBoxOk 22
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_15 :
    b6s1_00_odBoxOk 22
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_16 :
    b6s1_00_odBoxOk 22
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_17 :
    b6s1_00_odBoxOk 22
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_18 :
    b6s1_00_odBoxOk 22
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od22_19 :
    b6s1_00_odBoxOk 22
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 22
      48 1 23 1 b6s1_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od22_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od23_0 :
    b6s1_00_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_1 :
    b6s1_00_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_2 :
    b6s1_00_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_3 :
    b6s1_00_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_4 :
    b6s1_00_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_5 :
    b6s1_00_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_6 :
    b6s1_00_odBoxOk 23
      ⟨107, 111, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_7 :
    b6s1_00_odBoxOk 23
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_8 :
    b6s1_00_odBoxOk 23
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_9 :
    b6s1_00_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_10 :
    b6s1_00_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_11 :
    b6s1_00_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_12 :
    b6s1_00_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_13 :
    b6s1_00_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_14 :
    b6s1_00_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_15 :
    b6s1_00_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_16 :
    b6s1_00_odBoxOk 23
      ⟨147, 155, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_17 :
    b6s1_00_odBoxOk 23
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_18 :
    b6s1_00_odBoxOk 23
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_19 :
    b6s1_00_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_20 :
    b6s1_00_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od23_21 :
    b6s1_00_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 23
      48 1 24 1 b6s1_00_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od23_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od24_0 :
    b6s1_00_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_1 :
    b6s1_00_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_2 :
    b6s1_00_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_3 :
    b6s1_00_odBoxOk 24
      ⟨53, 55, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_4 :
    b6s1_00_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_5 :
    b6s1_00_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_6 :
    b6s1_00_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_7 :
    b6s1_00_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_8 :
    b6s1_00_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_9 :
    b6s1_00_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_10 :
    b6s1_00_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_11 :
    b6s1_00_odBoxOk 24
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_12 :
    b6s1_00_odBoxOk 24
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_13 :
    b6s1_00_odBoxOk 24
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_14 :
    b6s1_00_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_15 :
    b6s1_00_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_16 :
    b6s1_00_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od24_17 :
    b6s1_00_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 24
      48 1 25 1 b6s1_00_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od24_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od25_0 :
    b6s1_00_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_1 :
    b6s1_00_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_2 :
    b6s1_00_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_3 :
    b6s1_00_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_4 :
    b6s1_00_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_5 :
    b6s1_00_odBoxOk 25
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_6 :
    b6s1_00_odBoxOk 25
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_7 :
    b6s1_00_odBoxOk 25
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_8 :
    b6s1_00_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_9 :
    b6s1_00_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_10 :
    b6s1_00_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_11 :
    b6s1_00_odBoxOk 25
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_12 :
    b6s1_00_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_13 :
    b6s1_00_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_14 :
    b6s1_00_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_15 :
    b6s1_00_odBoxOk 25
      ⟨153, 161, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_16 :
    b6s1_00_odBoxOk 25
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_17 :
    b6s1_00_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_18 :
    b6s1_00_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od25_19 :
    b6s1_00_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 25
      48 1 26 1 b6s1_00_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od25_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s1_00_od26_0 :
    b6s1_00_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_1 :
    b6s1_00_odBoxOk 26
      ⟨55, 56, 2, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_2 :
    b6s1_00_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_3 :
    b6s1_00_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_4 :
    b6s1_00_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_5 :
    b6s1_00_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_6 :
    b6s1_00_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_7 :
    b6s1_00_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_8 :
    b6s1_00_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_9 :
    b6s1_00_odBoxOk 26
      ⟨69, 73, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_10 :
    b6s1_00_odBoxOk 26
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_11 :
    b6s1_00_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_12 :
    b6s1_00_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_13 :
    b6s1_00_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_14 :
    b6s1_00_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_00_od26_15 :
    b6s1_00_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_00_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_00_pPos b6s1_00_pNeg b6s1_00_pPosCol b6s1_00_pNegCol
      5170 5177 13920 13925 10000 26
      48 1 27 1 b6s1_00_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_00_od26_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
