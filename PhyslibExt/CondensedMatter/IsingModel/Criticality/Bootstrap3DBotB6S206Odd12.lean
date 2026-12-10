/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S206Core

/-!
# Mixed Odd Chunk 12 for `[0.5177,0.5184]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..20]` for `b6s2_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_06_od15_0 :
    b6s2_06_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_1 :
    b6s2_06_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_2 :
    b6s2_06_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_3 :
    b6s2_06_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_4 :
    b6s2_06_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_5 :
    b6s2_06_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_6 :
    b6s2_06_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_7 :
    b6s2_06_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_8 :
    b6s2_06_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_9 :
    b6s2_06_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_10 :
    b6s2_06_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_11 :
    b6s2_06_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_12 :
    b6s2_06_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_13 :
    b6s2_06_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_14 :
    b6s2_06_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_15 :
    b6s2_06_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_16 :
    b6s2_06_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_17 :
    b6s2_06_odBoxOk 15
      ⟨91, 95, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_18 :
    b6s2_06_odBoxOk 15
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_19 :
    b6s2_06_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_20 :
    b6s2_06_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_21 :
    b6s2_06_odBoxOk 15
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_22 :
    b6s2_06_odBoxOk 15
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_23 :
    b6s2_06_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_24 :
    b6s2_06_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_25 :
    b6s2_06_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_26 :
    b6s2_06_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_27 :
    b6s2_06_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_28 :
    b6s2_06_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_29 :
    b6s2_06_odBoxOk 15
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_30 :
    b6s2_06_odBoxOk 15
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_31 :
    b6s2_06_odBoxOk 15
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_32 :
    b6s2_06_odBoxOk 15
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_33 :
    b6s2_06_odBoxOk 15
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_34 :
    b6s2_06_odBoxOk 15
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_35 :
    b6s2_06_odBoxOk 15
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od15_36 :
    b6s2_06_odBoxOk 15
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 15
      48 1 16 1 b6s2_06_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2_06_od16_0 :
    b6s2_06_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_1 :
    b6s2_06_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_2 :
    b6s2_06_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_3 :
    b6s2_06_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_4 :
    b6s2_06_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_5 :
    b6s2_06_odBoxOk 16
      ⟨73, 74, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_6 :
    b6s2_06_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_7 :
    b6s2_06_odBoxOk 16
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_8 :
    b6s2_06_odBoxOk 16
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_9 :
    b6s2_06_odBoxOk 16
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_10 :
    b6s2_06_odBoxOk 16
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_11 :
    b6s2_06_odBoxOk 16
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_12 :
    b6s2_06_odBoxOk 16
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_13 :
    b6s2_06_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_14 :
    b6s2_06_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_15 :
    b6s2_06_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_16 :
    b6s2_06_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_17 :
    b6s2_06_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_18 :
    b6s2_06_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_19 :
    b6s2_06_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_20 :
    b6s2_06_odBoxOk 16
      ⟨25, 26, 1, 23, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_21 :
    b6s2_06_odBoxOk 16
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_22 :
    b6s2_06_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_23 :
    b6s2_06_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_24 :
    b6s2_06_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_25 :
    b6s2_06_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_26 :
    b6s2_06_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_27 :
    b6s2_06_odBoxOk 16
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_28 :
    b6s2_06_odBoxOk 16
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_29 :
    b6s2_06_odBoxOk 16
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_30 :
    b6s2_06_odBoxOk 16
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_31 :
    b6s2_06_odBoxOk 16
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_32 :
    b6s2_06_odBoxOk 16
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_33 :
    b6s2_06_odBoxOk 16
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_34 :
    b6s2_06_odBoxOk 16
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_35 :
    b6s2_06_odBoxOk 16
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_36 :
    b6s2_06_odBoxOk 16
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od16_37 :
    b6s2_06_odBoxOk 16
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 16
      48 1 17 1 b6s2_06_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od16_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2_06_od17_0 :
    b6s2_06_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_1 :
    b6s2_06_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_2 :
    b6s2_06_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_3 :
    b6s2_06_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_4 :
    b6s2_06_odBoxOk 17
      ⟨38, 39, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_5 :
    b6s2_06_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_6 :
    b6s2_06_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_7 :
    b6s2_06_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_8 :
    b6s2_06_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_9 :
    b6s2_06_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_10 :
    b6s2_06_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_11 :
    b6s2_06_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_12 :
    b6s2_06_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_13 :
    b6s2_06_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_14 :
    b6s2_06_odBoxOk 17
      ⟨24, 25, 1, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_15 :
    b6s2_06_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_16 :
    b6s2_06_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_17 :
    b6s2_06_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_18 :
    b6s2_06_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_19 :
    b6s2_06_odBoxOk 17
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_20 :
    b6s2_06_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_21 :
    b6s2_06_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_22 :
    b6s2_06_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_23 :
    b6s2_06_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_24 :
    b6s2_06_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_25 :
    b6s2_06_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_26 :
    b6s2_06_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_27 :
    b6s2_06_odBoxOk 17
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_28 :
    b6s2_06_odBoxOk 17
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_29 :
    b6s2_06_odBoxOk 17
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_30 :
    b6s2_06_odBoxOk 17
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_31 :
    b6s2_06_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od17_32 :
    b6s2_06_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 17
      48 1 18 1 b6s2_06_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od17_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2_06_od18_0 :
    b6s2_06_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_1 :
    b6s2_06_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_2 :
    b6s2_06_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_3 :
    b6s2_06_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_4 :
    b6s2_06_odBoxOk 18
      ⟨40, 41, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_5 :
    b6s2_06_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_6 :
    b6s2_06_odBoxOk 18
      ⟨42, 43, 2, 27, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_7 :
    b6s2_06_odBoxOk 18
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_8 :
    b6s2_06_odBoxOk 18
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_9 :
    b6s2_06_odBoxOk 18
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_10 :
    b6s2_06_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_11 :
    b6s2_06_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_12 :
    b6s2_06_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_13 :
    b6s2_06_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_14 :
    b6s2_06_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_15 :
    b6s2_06_odBoxOk 18
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_16 :
    b6s2_06_odBoxOk 18
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_17 :
    b6s2_06_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_18 :
    b6s2_06_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_19 :
    b6s2_06_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_20 :
    b6s2_06_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_21 :
    b6s2_06_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_22 :
    b6s2_06_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_23 :
    b6s2_06_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_24 :
    b6s2_06_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_25 :
    b6s2_06_odBoxOk 18
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_26 :
    b6s2_06_odBoxOk 18
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_27 :
    b6s2_06_odBoxOk 18
      ⟨75, 79, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_28 :
    b6s2_06_odBoxOk 18
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_29 :
    b6s2_06_odBoxOk 18
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_30 :
    b6s2_06_odBoxOk 18
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od18_31 :
    b6s2_06_odBoxOk 18
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 18
      48 1 19 1 b6s2_06_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od18_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2_06_od19_0 :
    b6s2_06_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_1 :
    b6s2_06_odBoxOk 19
      ⟨81, 83, 4, 28, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_2 :
    b6s2_06_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_3 :
    b6s2_06_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_4 :
    b6s2_06_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_5 :
    b6s2_06_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_6 :
    b6s2_06_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_7 :
    b6s2_06_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_8 :
    b6s2_06_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_9 :
    b6s2_06_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_10 :
    b6s2_06_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_11 :
    b6s2_06_odBoxOk 19
      ⟨101, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_12 :
    b6s2_06_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_13 :
    b6s2_06_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_14 :
    b6s2_06_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_15 :
    b6s2_06_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_16 :
    b6s2_06_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_17 :
    b6s2_06_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_18 :
    b6s2_06_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_19 :
    b6s2_06_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_20 :
    b6s2_06_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_21 :
    b6s2_06_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_22 :
    b6s2_06_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_23 :
    b6s2_06_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_24 :
    b6s2_06_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_25 :
    b6s2_06_odBoxOk 19
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_26 :
    b6s2_06_odBoxOk 19
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_27 :
    b6s2_06_odBoxOk 19
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_28 :
    b6s2_06_odBoxOk 19
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od19_29 :
    b6s2_06_odBoxOk 19
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 19
      48 1 20 1 b6s2_06_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od19_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2_06_od20_0 :
    b6s2_06_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_1 :
    b6s2_06_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_2 :
    b6s2_06_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_3 :
    b6s2_06_odBoxOk 20
      ⟨89, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_4 :
    b6s2_06_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_5 :
    b6s2_06_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_6 :
    b6s2_06_odBoxOk 20
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_7 :
    b6s2_06_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_8 :
    b6s2_06_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_9 :
    b6s2_06_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_10 :
    b6s2_06_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_11 :
    b6s2_06_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_12 :
    b6s2_06_odBoxOk 20
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_13 :
    b6s2_06_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_14 :
    b6s2_06_odBoxOk 20
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_15 :
    b6s2_06_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_16 :
    b6s2_06_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_17 :
    b6s2_06_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_18 :
    b6s2_06_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_19 :
    b6s2_06_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_20 :
    b6s2_06_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_21 :
    b6s2_06_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_22 :
    b6s2_06_odBoxOk 20
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_23 :
    b6s2_06_odBoxOk 20
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_24 :
    b6s2_06_odBoxOk 20
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_25 :
    b6s2_06_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_26 :
    b6s2_06_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_27 :
    b6s2_06_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od20_28 :
    b6s2_06_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2_06_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 20
      48 1 21 1 b6s2_06_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od20_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
