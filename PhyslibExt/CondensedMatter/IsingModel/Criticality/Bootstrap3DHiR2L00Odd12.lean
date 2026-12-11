/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 12 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..23]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od16_0 :
    hr2l_00_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_1 :
    hr2l_00_odBoxOk 16
      ⟨69, 71, 4, 31, 9, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_2 :
    hr2l_00_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_3 :
    hr2l_00_odBoxOk 16
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_4 :
    hr2l_00_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_5 :
    hr2l_00_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_6 :
    hr2l_00_odBoxOk 16
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_7 :
    hr2l_00_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_8 :
    hr2l_00_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_9 :
    hr2l_00_odBoxOk 16
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_10 :
    hr2l_00_odBoxOk 16
      ⟨22, 23, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_11 :
    hr2l_00_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_12 :
    hr2l_00_odBoxOk 16
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_13 :
    hr2l_00_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_14 :
    hr2l_00_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_15 :
    hr2l_00_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_16 :
    hr2l_00_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_17 :
    hr2l_00_odBoxOk 16
      ⟨29, 31, 1, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_18 :
    hr2l_00_odBoxOk 16
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_19 :
    hr2l_00_odBoxOk 16
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_20 :
    hr2l_00_odBoxOk 16
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_21 :
    hr2l_00_odBoxOk 16
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_22 :
    hr2l_00_odBoxOk 16
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_23 :
    hr2l_00_odBoxOk 16
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_24 :
    hr2l_00_odBoxOk 16
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od16_25 :
    hr2l_00_odBoxOk 16
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 16
      48 1 17 1 hr2l_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od16_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od17_0 :
    hr2l_00_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_1 :
    hr2l_00_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_2 :
    hr2l_00_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_3 :
    hr2l_00_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_4 :
    hr2l_00_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_5 :
    hr2l_00_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_6 :
    hr2l_00_odBoxOk 17
      ⟨39, 40, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_7 :
    hr2l_00_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_8 :
    hr2l_00_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_9 :
    hr2l_00_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_10 :
    hr2l_00_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_11 :
    hr2l_00_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_12 :
    hr2l_00_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_13 :
    hr2l_00_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_14 :
    hr2l_00_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_15 :
    hr2l_00_odBoxOk 17
      ⟨24, 25, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_16 :
    hr2l_00_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_17 :
    hr2l_00_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_18 :
    hr2l_00_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_19 :
    hr2l_00_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_20 :
    hr2l_00_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_21 :
    hr2l_00_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_22 :
    hr2l_00_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_23 :
    hr2l_00_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_24 :
    hr2l_00_odBoxOk 17
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_25 :
    hr2l_00_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_26 :
    hr2l_00_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_27 :
    hr2l_00_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_28 :
    hr2l_00_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_29 :
    hr2l_00_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od17_30 :
    hr2l_00_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 17
      48 1 18 1 hr2l_00_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od17_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od18_0 :
    hr2l_00_odBoxOk 18
      ⟨38, 39, 2, 29, 10, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_1 :
    hr2l_00_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_2 :
    hr2l_00_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_3 :
    hr2l_00_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_4 :
    hr2l_00_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_5 :
    hr2l_00_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_6 :
    hr2l_00_odBoxOk 18
      ⟨87, 91, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_7 :
    hr2l_00_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_8 :
    hr2l_00_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_9 :
    hr2l_00_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_10 :
    hr2l_00_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_11 :
    hr2l_00_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_12 :
    hr2l_00_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_13 :
    hr2l_00_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_14 :
    hr2l_00_odBoxOk 18
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_15 :
    hr2l_00_odBoxOk 18
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_16 :
    hr2l_00_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_17 :
    hr2l_00_odBoxOk 18
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_18 :
    hr2l_00_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_19 :
    hr2l_00_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_20 :
    hr2l_00_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_21 :
    hr2l_00_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od18_22 :
    hr2l_00_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 18
      48 1 19 1 hr2l_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od19_0 :
    hr2l_00_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_1 :
    hr2l_00_odBoxOk 19
      ⟨81, 83, 4, 28, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_2 :
    hr2l_00_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_3 :
    hr2l_00_odBoxOk 19
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_4 :
    hr2l_00_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_5 :
    hr2l_00_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_6 :
    hr2l_00_odBoxOk 19
      ⟨45, 46, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_7 :
    hr2l_00_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_8 :
    hr2l_00_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_9 :
    hr2l_00_odBoxOk 19
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_10 :
    hr2l_00_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_11 :
    hr2l_00_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_12 :
    hr2l_00_odBoxOk 19
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_13 :
    hr2l_00_odBoxOk 19
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_14 :
    hr2l_00_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_15 :
    hr2l_00_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_16 :
    hr2l_00_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_17 :
    hr2l_00_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_18 :
    hr2l_00_odBoxOk 19
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_19 :
    hr2l_00_odBoxOk 19
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_20 :
    hr2l_00_odBoxOk 19
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_21 :
    hr2l_00_odBoxOk 19
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_22 :
    hr2l_00_odBoxOk 19
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_23 :
    hr2l_00_odBoxOk 19
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_24 :
    hr2l_00_odBoxOk 19
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_25 :
    hr2l_00_odBoxOk 19
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_26 :
    hr2l_00_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od19_27 :
    hr2l_00_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 19
      48 1 20 1 hr2l_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od19_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od20_0 :
    hr2l_00_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_1 :
    hr2l_00_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_2 :
    hr2l_00_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_3 :
    hr2l_00_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_4 :
    hr2l_00_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_5 :
    hr2l_00_odBoxOk 20
      ⟨93, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_6 :
    hr2l_00_odBoxOk 20
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_7 :
    hr2l_00_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_8 :
    hr2l_00_odBoxOk 20
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_9 :
    hr2l_00_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_10 :
    hr2l_00_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_11 :
    hr2l_00_odBoxOk 20
      ⟨117, 125, 4, 19, 12, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_12 :
    hr2l_00_odBoxOk 20
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_13 :
    hr2l_00_odBoxOk 20
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_14 :
    hr2l_00_odBoxOk 20
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_15 :
    hr2l_00_odBoxOk 20
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_16 :
    hr2l_00_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_17 :
    hr2l_00_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_18 :
    hr2l_00_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od20_19 :
    hr2l_00_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 20
      48 1 21 1 hr2l_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od21_0 :
    hr2l_00_odBoxOk 21
      ⟨44, 45, 2, 26, 12, 0, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_1 :
    hr2l_00_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_2 :
    hr2l_00_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_3 :
    hr2l_00_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_4 :
    hr2l_00_odBoxOk 21
      ⟨95, 97, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_5 :
    hr2l_00_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_6 :
    hr2l_00_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_7 :
    hr2l_00_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_8 :
    hr2l_00_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_9 :
    hr2l_00_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_10 :
    hr2l_00_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_11 :
    hr2l_00_odBoxOk 21
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_12 :
    hr2l_00_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_13 :
    hr2l_00_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_14 :
    hr2l_00_odBoxOk 21
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_15 :
    hr2l_00_odBoxOk 21
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_16 :
    hr2l_00_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_17 :
    hr2l_00_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_18 :
    hr2l_00_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_19 :
    hr2l_00_odBoxOk 21
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_20 :
    hr2l_00_odBoxOk 21
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_21 :
    hr2l_00_odBoxOk 21
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_22 :
    hr2l_00_odBoxOk 21
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_23 :
    hr2l_00_odBoxOk 21
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_24 :
    hr2l_00_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od21_25 :
    hr2l_00_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 21
      48 1 22 1 hr2l_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od21_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od22_0 :
    hr2l_00_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_1 :
    hr2l_00_odBoxOk 22
      ⟨47, 48, 2, 25, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_2 :
    hr2l_00_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_3 :
    hr2l_00_odBoxOk 22
      ⟨49, 51, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_4 :
    hr2l_00_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_5 :
    hr2l_00_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_6 :
    hr2l_00_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_7 :
    hr2l_00_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_8 :
    hr2l_00_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_9 :
    hr2l_00_odBoxOk 22
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_10 :
    hr2l_00_odBoxOk 22
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_11 :
    hr2l_00_odBoxOk 22
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_12 :
    hr2l_00_odBoxOk 22
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_13 :
    hr2l_00_odBoxOk 22
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_14 :
    hr2l_00_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_15 :
    hr2l_00_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od22_16 :
    hr2l_00_odBoxOk 22
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 22
      48 1 23 1 hr2l_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od22_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr2l_00_od23_0 :
    hr2l_00_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_1 :
    hr2l_00_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_2 :
    hr2l_00_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_3 :
    hr2l_00_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_4 :
    hr2l_00_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_5 :
    hr2l_00_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_6 :
    hr2l_00_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_7 :
    hr2l_00_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_8 :
    hr2l_00_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_9 :
    hr2l_00_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_10 :
    hr2l_00_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_11 :
    hr2l_00_odBoxOk 23
      ⟨117, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_12 :
    hr2l_00_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_13 :
    hr2l_00_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_14 :
    hr2l_00_odBoxOk 23
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_15 :
    hr2l_00_odBoxOk 23
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_16 :
    hr2l_00_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_17 :
    hr2l_00_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_18 :
    hr2l_00_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_19 :
    hr2l_00_odBoxOk 23
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_20 :
    hr2l_00_odBoxOk 23
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_21 :
    hr2l_00_odBoxOk 23
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_22 :
    hr2l_00_odBoxOk 23
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_23 :
    hr2l_00_odBoxOk 23
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od23_24 :
    hr2l_00_odBoxOk 23
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 23
      48 1 24 1 hr2l_00_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od23_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
