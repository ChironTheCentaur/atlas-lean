/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.51125,0.512]x[1.2425,1.24375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..22]` for `m5b_18bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bba_od15_0 :
    m5b_18bba_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_1 :
    m5b_18bba_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_2 :
    m5b_18bba_odBoxOk 15
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_3 :
    m5b_18bba_odBoxOk 15
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_4 :
    m5b_18bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_5 :
    m5b_18bba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_6 :
    m5b_18bba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_7 :
    m5b_18bba_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_8 :
    m5b_18bba_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_9 :
    m5b_18bba_odBoxOk 15
      ⟨74, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_10 :
    m5b_18bba_odBoxOk 15
      ⟨75, 76, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_11 :
    m5b_18bba_odBoxOk 15
      ⟨76, 77, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_12 :
    m5b_18bba_odBoxOk 15
      ⟨77, 78, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_13 :
    m5b_18bba_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_14 :
    m5b_18bba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_15 :
    m5b_18bba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_16 :
    m5b_18bba_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_17 :
    m5b_18bba_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_18 :
    m5b_18bba_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_19 :
    m5b_18bba_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_20 :
    m5b_18bba_odBoxOk 15
      ⟨23, 24, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_21 :
    m5b_18bba_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_22 :
    m5b_18bba_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_23 :
    m5b_18bba_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_24 :
    m5b_18bba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_25 :
    m5b_18bba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_26 :
    m5b_18bba_odBoxOk 15
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_27 :
    m5b_18bba_odBoxOk 15
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_28 :
    m5b_18bba_odBoxOk 15
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_29 :
    m5b_18bba_odBoxOk 15
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_30 :
    m5b_18bba_odBoxOk 15
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_31 :
    m5b_18bba_odBoxOk 15
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_32 :
    m5b_18bba_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_33 :
    m5b_18bba_odBoxOk 15
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_34 :
    m5b_18bba_odBoxOk 15
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_35 :
    m5b_18bba_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od15_36 :
    m5b_18bba_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 15
      48 1 16 1 m5b_18bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od16_0 :
    m5b_18bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_1 :
    m5b_18bba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_2 :
    m5b_18bba_odBoxOk 16
      ⟨35, 36, 2, 31, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_3 :
    m5b_18bba_odBoxOk 16
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_4 :
    m5b_18bba_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_5 :
    m5b_18bba_odBoxOk 16
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_6 :
    m5b_18bba_odBoxOk 16
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_7 :
    m5b_18bba_odBoxOk 16
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_8 :
    m5b_18bba_odBoxOk 16
      ⟨21, 22, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_9 :
    m5b_18bba_odBoxOk 16
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_10 :
    m5b_18bba_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_11 :
    m5b_18bba_odBoxOk 16
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_12 :
    m5b_18bba_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_13 :
    m5b_18bba_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_14 :
    m5b_18bba_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_15 :
    m5b_18bba_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_16 :
    m5b_18bba_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_17 :
    m5b_18bba_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_18 :
    m5b_18bba_odBoxOk 16
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_19 :
    m5b_18bba_odBoxOk 16
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_20 :
    m5b_18bba_odBoxOk 16
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_21 :
    m5b_18bba_odBoxOk 16
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_22 :
    m5b_18bba_odBoxOk 16
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_23 :
    m5b_18bba_odBoxOk 16
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_24 :
    m5b_18bba_odBoxOk 16
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_25 :
    m5b_18bba_odBoxOk 16
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od16_26 :
    m5b_18bba_odBoxOk 16
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 16
      48 1 17 1 m5b_18bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od16_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od17_0 :
    m5b_18bba_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_1 :
    m5b_18bba_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_2 :
    m5b_18bba_odBoxOk 17
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_3 :
    m5b_18bba_odBoxOk 17
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_4 :
    m5b_18bba_odBoxOk 17
      ⟨79, 80, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_5 :
    m5b_18bba_odBoxOk 17
      ⟨80, 81, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_6 :
    m5b_18bba_odBoxOk 17
      ⟨81, 82, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_7 :
    m5b_18bba_odBoxOk 17
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_8 :
    m5b_18bba_odBoxOk 17
      ⟨83, 84, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_9 :
    m5b_18bba_odBoxOk 17
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_10 :
    m5b_18bba_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_11 :
    m5b_18bba_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_12 :
    m5b_18bba_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_13 :
    m5b_18bba_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_14 :
    m5b_18bba_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_15 :
    m5b_18bba_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_16 :
    m5b_18bba_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_17 :
    m5b_18bba_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_18 :
    m5b_18bba_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_19 :
    m5b_18bba_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_20 :
    m5b_18bba_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_21 :
    m5b_18bba_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_22 :
    m5b_18bba_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_23 :
    m5b_18bba_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_24 :
    m5b_18bba_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_25 :
    m5b_18bba_odBoxOk 17
      ⟨33, 35, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_26 :
    m5b_18bba_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_27 :
    m5b_18bba_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_28 :
    m5b_18bba_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_29 :
    m5b_18bba_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_30 :
    m5b_18bba_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od17_31 :
    m5b_18bba_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 17
      48 1 18 1 m5b_18bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od18_0 :
    m5b_18bba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_1 :
    m5b_18bba_odBoxOk 18
      ⟨77, 79, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_2 :
    m5b_18bba_odBoxOk 18
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_3 :
    m5b_18bba_odBoxOk 18
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_4 :
    m5b_18bba_odBoxOk 18
      ⟨83, 87, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_5 :
    m5b_18bba_odBoxOk 18
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_6 :
    m5b_18bba_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_7 :
    m5b_18bba_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_8 :
    m5b_18bba_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_9 :
    m5b_18bba_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_10 :
    m5b_18bba_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_11 :
    m5b_18bba_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_12 :
    m5b_18bba_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_13 :
    m5b_18bba_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_14 :
    m5b_18bba_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_15 :
    m5b_18bba_odBoxOk 18
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_16 :
    m5b_18bba_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_17 :
    m5b_18bba_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_18 :
    m5b_18bba_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_19 :
    m5b_18bba_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_20 :
    m5b_18bba_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_21 :
    m5b_18bba_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od18_22 :
    m5b_18bba_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 18
      48 1 19 1 m5b_18bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od18_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od19_0 :
    m5b_18bba_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_1 :
    m5b_18bba_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_2 :
    m5b_18bba_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_3 :
    m5b_18bba_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_4 :
    m5b_18bba_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_5 :
    m5b_18bba_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_6 :
    m5b_18bba_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_7 :
    m5b_18bba_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_8 :
    m5b_18bba_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_9 :
    m5b_18bba_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_10 :
    m5b_18bba_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_11 :
    m5b_18bba_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_12 :
    m5b_18bba_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_13 :
    m5b_18bba_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_14 :
    m5b_18bba_odBoxOk 19
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_15 :
    m5b_18bba_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_16 :
    m5b_18bba_odBoxOk 19
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_17 :
    m5b_18bba_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_18 :
    m5b_18bba_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_19 :
    m5b_18bba_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_20 :
    m5b_18bba_odBoxOk 19
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_21 :
    m5b_18bba_odBoxOk 19
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_22 :
    m5b_18bba_odBoxOk 19
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_23 :
    m5b_18bba_odBoxOk 19
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_24 :
    m5b_18bba_odBoxOk 19
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_25 :
    m5b_18bba_odBoxOk 19
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_26 :
    m5b_18bba_odBoxOk 19
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_27 :
    m5b_18bba_odBoxOk 19
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od19_28 :
    m5b_18bba_odBoxOk 19
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 19
      48 1 20 1 m5b_18bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od19_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od20_0 :
    m5b_18bba_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_1 :
    m5b_18bba_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_2 :
    m5b_18bba_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_3 :
    m5b_18bba_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_4 :
    m5b_18bba_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_5 :
    m5b_18bba_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_6 :
    m5b_18bba_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_7 :
    m5b_18bba_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_8 :
    m5b_18bba_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_9 :
    m5b_18bba_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_10 :
    m5b_18bba_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_11 :
    m5b_18bba_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_12 :
    m5b_18bba_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_13 :
    m5b_18bba_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_14 :
    m5b_18bba_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_15 :
    m5b_18bba_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_16 :
    m5b_18bba_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_17 :
    m5b_18bba_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_18 :
    m5b_18bba_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od20_19 :
    m5b_18bba_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 20
      48 1 21 1 m5b_18bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od21_0 :
    m5b_18bba_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_1 :
    m5b_18bba_odBoxOk 21
      ⟨45, 46, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_2 :
    m5b_18bba_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_3 :
    m5b_18bba_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_4 :
    m5b_18bba_odBoxOk 21
      ⟨48, 49, 2, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_5 :
    m5b_18bba_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_6 :
    m5b_18bba_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_7 :
    m5b_18bba_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_8 :
    m5b_18bba_odBoxOk 21
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_9 :
    m5b_18bba_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_10 :
    m5b_18bba_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_11 :
    m5b_18bba_odBoxOk 21
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_12 :
    m5b_18bba_odBoxOk 21
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_13 :
    m5b_18bba_odBoxOk 21
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_14 :
    m5b_18bba_odBoxOk 21
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_15 :
    m5b_18bba_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_16 :
    m5b_18bba_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_17 :
    m5b_18bba_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_18 :
    m5b_18bba_odBoxOk 21
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_19 :
    m5b_18bba_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_20 :
    m5b_18bba_odBoxOk 21
      ⟨71, 75, 2, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_21 :
    m5b_18bba_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_22 :
    m5b_18bba_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_23 :
    m5b_18bba_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_24 :
    m5b_18bba_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od21_25 :
    m5b_18bba_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 21
      48 1 22 1 m5b_18bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od21_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_18bba_od22_0 :
    m5b_18bba_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_1 :
    m5b_18bba_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_2 :
    m5b_18bba_odBoxOk 22
      ⟨24, 25, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_3 :
    m5b_18bba_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_4 :
    m5b_18bba_odBoxOk 22
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_5 :
    m5b_18bba_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_6 :
    m5b_18bba_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_7 :
    m5b_18bba_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_8 :
    m5b_18bba_odBoxOk 22
      ⟨30, 32, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_9 :
    m5b_18bba_odBoxOk 22
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_10 :
    m5b_18bba_odBoxOk 22
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_11 :
    m5b_18bba_odBoxOk 22
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_12 :
    m5b_18bba_odBoxOk 22
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_13 :
    m5b_18bba_odBoxOk 22
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_14 :
    m5b_18bba_odBoxOk 22
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_15 :
    m5b_18bba_odBoxOk 22
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od22_16 :
    m5b_18bba_odBoxOk 22
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 22
      48 1 23 1 m5b_18bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od22_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
