/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 12 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..24]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od16_0 :
    b5bm_01bb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_1 :
    b5bm_01bb_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_2 :
    b5bm_01bb_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_3 :
    b5bm_01bb_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_4 :
    b5bm_01bb_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_5 :
    b5bm_01bb_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_6 :
    b5bm_01bb_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_7 :
    b5bm_01bb_odBoxOk 16
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_8 :
    b5bm_01bb_odBoxOk 16
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_9 :
    b5bm_01bb_odBoxOk 16
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_10 :
    b5bm_01bb_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_11 :
    b5bm_01bb_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_12 :
    b5bm_01bb_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_13 :
    b5bm_01bb_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_14 :
    b5bm_01bb_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_15 :
    b5bm_01bb_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_16 :
    b5bm_01bb_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_17 :
    b5bm_01bb_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_18 :
    b5bm_01bb_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_19 :
    b5bm_01bb_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_20 :
    b5bm_01bb_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_21 :
    b5bm_01bb_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_22 :
    b5bm_01bb_odBoxOk 16
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_23 :
    b5bm_01bb_odBoxOk 16
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_24 :
    b5bm_01bb_odBoxOk 16
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_25 :
    b5bm_01bb_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_26 :
    b5bm_01bb_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_27 :
    b5bm_01bb_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_28 :
    b5bm_01bb_odBoxOk 16
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_29 :
    b5bm_01bb_odBoxOk 16
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_30 :
    b5bm_01bb_odBoxOk 16
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_31 :
    b5bm_01bb_odBoxOk 16
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_32 :
    b5bm_01bb_odBoxOk 16
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_33 :
    b5bm_01bb_odBoxOk 16
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_34 :
    b5bm_01bb_odBoxOk 16
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_35 :
    b5bm_01bb_odBoxOk 16
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_36 :
    b5bm_01bb_odBoxOk 16
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_37 :
    b5bm_01bb_odBoxOk 16
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_38 :
    b5bm_01bb_odBoxOk 16
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_39 :
    b5bm_01bb_odBoxOk 16
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_40 :
    b5bm_01bb_odBoxOk 16
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_41 :
    b5bm_01bb_odBoxOk 16
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od16_42 :
    b5bm_01bb_odBoxOk 16
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 16
      48 1 17 1 b5bm_01bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od16_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od17_0 :
    b5bm_01bb_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_1 :
    b5bm_01bb_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_2 :
    b5bm_01bb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_3 :
    b5bm_01bb_odBoxOk 17
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_4 :
    b5bm_01bb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_5 :
    b5bm_01bb_odBoxOk 17
      ⟨77, 79, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_6 :
    b5bm_01bb_odBoxOk 17
      ⟨79, 81, 4, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_7 :
    b5bm_01bb_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_8 :
    b5bm_01bb_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_9 :
    b5bm_01bb_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_10 :
    b5bm_01bb_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_11 :
    b5bm_01bb_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_12 :
    b5bm_01bb_odBoxOk 17
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_13 :
    b5bm_01bb_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_14 :
    b5bm_01bb_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_15 :
    b5bm_01bb_odBoxOk 17
      ⟨97, 101, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_16 :
    b5bm_01bb_odBoxOk 17
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_17 :
    b5bm_01bb_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_18 :
    b5bm_01bb_odBoxOk 17
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_19 :
    b5bm_01bb_odBoxOk 17
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_20 :
    b5bm_01bb_odBoxOk 17
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_21 :
    b5bm_01bb_odBoxOk 17
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_22 :
    b5bm_01bb_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_23 :
    b5bm_01bb_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_24 :
    b5bm_01bb_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_25 :
    b5bm_01bb_odBoxOk 17
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_26 :
    b5bm_01bb_odBoxOk 17
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_27 :
    b5bm_01bb_odBoxOk 17
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_28 :
    b5bm_01bb_odBoxOk 17
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_29 :
    b5bm_01bb_odBoxOk 17
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_30 :
    b5bm_01bb_odBoxOk 17
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od17_31 :
    b5bm_01bb_odBoxOk 17
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 17
      48 1 18 1 b5bm_01bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od18_0 :
    b5bm_01bb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_1 :
    b5bm_01bb_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_2 :
    b5bm_01bb_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_3 :
    b5bm_01bb_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_4 :
    b5bm_01bb_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_5 :
    b5bm_01bb_odBoxOk 18
      ⟨81, 83, 4, 28, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_6 :
    b5bm_01bb_odBoxOk 18
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_7 :
    b5bm_01bb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_8 :
    b5bm_01bb_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_9 :
    b5bm_01bb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_10 :
    b5bm_01bb_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_11 :
    b5bm_01bb_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_12 :
    b5bm_01bb_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_13 :
    b5bm_01bb_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_14 :
    b5bm_01bb_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_15 :
    b5bm_01bb_odBoxOk 18
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_16 :
    b5bm_01bb_odBoxOk 18
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_17 :
    b5bm_01bb_odBoxOk 18
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_18 :
    b5bm_01bb_odBoxOk 18
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_19 :
    b5bm_01bb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_20 :
    b5bm_01bb_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_21 :
    b5bm_01bb_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_22 :
    b5bm_01bb_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_23 :
    b5bm_01bb_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_24 :
    b5bm_01bb_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_25 :
    b5bm_01bb_odBoxOk 18
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_26 :
    b5bm_01bb_odBoxOk 18
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_27 :
    b5bm_01bb_odBoxOk 18
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_28 :
    b5bm_01bb_odBoxOk 18
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_29 :
    b5bm_01bb_odBoxOk 18
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_30 :
    b5bm_01bb_odBoxOk 18
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_31 :
    b5bm_01bb_odBoxOk 18
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_32 :
    b5bm_01bb_odBoxOk 18
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_33 :
    b5bm_01bb_odBoxOk 18
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_34 :
    b5bm_01bb_odBoxOk 18
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_35 :
    b5bm_01bb_odBoxOk 18
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od18_36 :
    b5bm_01bb_odBoxOk 18
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 18
      48 1 19 1 b5bm_01bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od18_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od19_0 :
    b5bm_01bb_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_1 :
    b5bm_01bb_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_2 :
    b5bm_01bb_odBoxOk 19
      ⟨82, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_3 :
    b5bm_01bb_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_4 :
    b5bm_01bb_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_5 :
    b5bm_01bb_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_6 :
    b5bm_01bb_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_7 :
    b5bm_01bb_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_8 :
    b5bm_01bb_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_9 :
    b5bm_01bb_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_10 :
    b5bm_01bb_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_11 :
    b5bm_01bb_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_12 :
    b5bm_01bb_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_13 :
    b5bm_01bb_odBoxOk 19
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_14 :
    b5bm_01bb_odBoxOk 19
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_15 :
    b5bm_01bb_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_16 :
    b5bm_01bb_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_17 :
    b5bm_01bb_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_18 :
    b5bm_01bb_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_19 :
    b5bm_01bb_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_20 :
    b5bm_01bb_odBoxOk 19
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_21 :
    b5bm_01bb_odBoxOk 19
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_22 :
    b5bm_01bb_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_23 :
    b5bm_01bb_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_24 :
    b5bm_01bb_odBoxOk 19
      ⟨73, 77, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_25 :
    b5bm_01bb_odBoxOk 19
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_26 :
    b5bm_01bb_odBoxOk 19
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_27 :
    b5bm_01bb_odBoxOk 19
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_28 :
    b5bm_01bb_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od19_29 :
    b5bm_01bb_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 19
      48 1 20 1 b5bm_01bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od19_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od20_0 :
    b5bm_01bb_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_1 :
    b5bm_01bb_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_2 :
    b5bm_01bb_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_3 :
    b5bm_01bb_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_4 :
    b5bm_01bb_odBoxOk 20
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_5 :
    b5bm_01bb_odBoxOk 20
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_6 :
    b5bm_01bb_odBoxOk 20
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_7 :
    b5bm_01bb_odBoxOk 20
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_8 :
    b5bm_01bb_odBoxOk 20
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_9 :
    b5bm_01bb_odBoxOk 20
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_10 :
    b5bm_01bb_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_11 :
    b5bm_01bb_odBoxOk 20
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_12 :
    b5bm_01bb_odBoxOk 20
      ⟨26, 27, 1, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_13 :
    b5bm_01bb_odBoxOk 20
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_14 :
    b5bm_01bb_odBoxOk 20
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_15 :
    b5bm_01bb_odBoxOk 20
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_16 :
    b5bm_01bb_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_17 :
    b5bm_01bb_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_18 :
    b5bm_01bb_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_19 :
    b5bm_01bb_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_20 :
    b5bm_01bb_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_21 :
    b5bm_01bb_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_22 :
    b5bm_01bb_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_23 :
    b5bm_01bb_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_24 :
    b5bm_01bb_odBoxOk 20
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_25 :
    b5bm_01bb_odBoxOk 20
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_26 :
    b5bm_01bb_odBoxOk 20
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_27 :
    b5bm_01bb_odBoxOk 20
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_28 :
    b5bm_01bb_odBoxOk 20
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_29 :
    b5bm_01bb_odBoxOk 20
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_30 :
    b5bm_01bb_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od20_31 :
    b5bm_01bb_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 20
      48 1 21 1 b5bm_01bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od20_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od21_0 :
    b5bm_01bb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_1 :
    b5bm_01bb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_2 :
    b5bm_01bb_odBoxOk 21
      ⟨91, 93, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_3 :
    b5bm_01bb_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_4 :
    b5bm_01bb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_5 :
    b5bm_01bb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_6 :
    b5bm_01bb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_7 :
    b5bm_01bb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_8 :
    b5bm_01bb_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_9 :
    b5bm_01bb_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_10 :
    b5bm_01bb_odBoxOk 21
      ⟨107, 111, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_11 :
    b5bm_01bb_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_12 :
    b5bm_01bb_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_13 :
    b5bm_01bb_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_14 :
    b5bm_01bb_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_15 :
    b5bm_01bb_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_16 :
    b5bm_01bb_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_17 :
    b5bm_01bb_odBoxOk 21
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_18 :
    b5bm_01bb_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_19 :
    b5bm_01bb_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_20 :
    b5bm_01bb_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_21 :
    b5bm_01bb_odBoxOk 21
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_22 :
    b5bm_01bb_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_23 :
    b5bm_01bb_odBoxOk 21
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_24 :
    b5bm_01bb_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od21_25 :
    b5bm_01bb_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 21
      48 1 22 1 b5bm_01bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od21_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od22_0 :
    b5bm_01bb_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_1 :
    b5bm_01bb_odBoxOk 22
      ⟨93, 94, 4, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_2 :
    b5bm_01bb_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_3 :
    b5bm_01bb_odBoxOk 22
      ⟨95, 97, 4, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_4 :
    b5bm_01bb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_5 :
    b5bm_01bb_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_6 :
    b5bm_01bb_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_7 :
    b5bm_01bb_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_8 :
    b5bm_01bb_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_9 :
    b5bm_01bb_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_10 :
    b5bm_01bb_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_11 :
    b5bm_01bb_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_12 :
    b5bm_01bb_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_13 :
    b5bm_01bb_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_14 :
    b5bm_01bb_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_15 :
    b5bm_01bb_odBoxOk 22
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_16 :
    b5bm_01bb_odBoxOk 22
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_17 :
    b5bm_01bb_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_18 :
    b5bm_01bb_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_19 :
    b5bm_01bb_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_20 :
    b5bm_01bb_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_21 :
    b5bm_01bb_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_22 :
    b5bm_01bb_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_23 :
    b5bm_01bb_odBoxOk 22
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_24 :
    b5bm_01bb_odBoxOk 22
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_25 :
    b5bm_01bb_odBoxOk 22
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_26 :
    b5bm_01bb_odBoxOk 22
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_27 :
    b5bm_01bb_odBoxOk 22
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od22_28 :
    b5bm_01bb_odBoxOk 22
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 22
      48 1 23 1 b5bm_01bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od23_0 :
    b5bm_01bb_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_1 :
    b5bm_01bb_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_2 :
    b5bm_01bb_odBoxOk 23
      ⟨99, 101, 4, 24, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_3 :
    b5bm_01bb_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_4 :
    b5bm_01bb_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_5 :
    b5bm_01bb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_6 :
    b5bm_01bb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_7 :
    b5bm_01bb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_8 :
    b5bm_01bb_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_9 :
    b5bm_01bb_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_10 :
    b5bm_01bb_odBoxOk 23
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_11 :
    b5bm_01bb_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_12 :
    b5bm_01bb_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_13 :
    b5bm_01bb_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_14 :
    b5bm_01bb_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_15 :
    b5bm_01bb_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_16 :
    b5bm_01bb_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_17 :
    b5bm_01bb_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_18 :
    b5bm_01bb_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_19 :
    b5bm_01bb_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_20 :
    b5bm_01bb_odBoxOk 23
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_21 :
    b5bm_01bb_odBoxOk 23
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_22 :
    b5bm_01bb_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od23_23 :
    b5bm_01bb_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 23
      48 1 24 1 b5bm_01bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od23_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od24_0 :
    b5bm_01bb_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_1 :
    b5bm_01bb_odBoxOk 24
      ⟨101, 103, 4, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_2 :
    b5bm_01bb_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_3 :
    b5bm_01bb_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_4 :
    b5bm_01bb_odBoxOk 24
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_5 :
    b5bm_01bb_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_6 :
    b5bm_01bb_odBoxOk 24
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_7 :
    b5bm_01bb_odBoxOk 24
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_8 :
    b5bm_01bb_odBoxOk 24
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_9 :
    b5bm_01bb_odBoxOk 24
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_10 :
    b5bm_01bb_odBoxOk 24
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_11 :
    b5bm_01bb_odBoxOk 24
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_12 :
    b5bm_01bb_odBoxOk 24
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_13 :
    b5bm_01bb_odBoxOk 24
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_14 :
    b5bm_01bb_odBoxOk 24
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_15 :
    b5bm_01bb_odBoxOk 24
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_16 :
    b5bm_01bb_odBoxOk 24
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_17 :
    b5bm_01bb_odBoxOk 24
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_18 :
    b5bm_01bb_odBoxOk 24
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_19 :
    b5bm_01bb_odBoxOk 24
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_20 :
    b5bm_01bb_odBoxOk 24
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_21 :
    b5bm_01bb_odBoxOk 24
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_22 :
    b5bm_01bb_odBoxOk 24
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od24_23 :
    b5bm_01bb_odBoxOk 24
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 24
      48 1 25 1 b5bm_01bb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od24_23 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
