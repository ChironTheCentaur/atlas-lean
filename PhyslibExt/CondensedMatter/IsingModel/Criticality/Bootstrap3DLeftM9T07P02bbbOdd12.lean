/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbbCore

/-!
# Mixed Odd Chunk 12 for `[0.51675,0.517]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..22]` for `m9t07p_02bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbb_od15_0 :
    m9t07p_02bbb_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_1 :
    m9t07p_02bbb_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_2 :
    m9t07p_02bbb_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_3 :
    m9t07p_02bbb_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_4 :
    m9t07p_02bbb_odBoxOk 15
      ⟨68, 69, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_5 :
    m9t07p_02bbb_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_6 :
    m9t07p_02bbb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_7 :
    m9t07p_02bbb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_8 :
    m9t07p_02bbb_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_9 :
    m9t07p_02bbb_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_10 :
    m9t07p_02bbb_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_11 :
    m9t07p_02bbb_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_12 :
    m9t07p_02bbb_odBoxOk 15
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_13 :
    m9t07p_02bbb_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_14 :
    m9t07p_02bbb_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_15 :
    m9t07p_02bbb_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_16 :
    m9t07p_02bbb_odBoxOk 15
      ⟨22, 23, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_17 :
    m9t07p_02bbb_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_18 :
    m9t07p_02bbb_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_19 :
    m9t07p_02bbb_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_20 :
    m9t07p_02bbb_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_21 :
    m9t07p_02bbb_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_22 :
    m9t07p_02bbb_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_23 :
    m9t07p_02bbb_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_24 :
    m9t07p_02bbb_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_25 :
    m9t07p_02bbb_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_26 :
    m9t07p_02bbb_odBoxOk 15
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_27 :
    m9t07p_02bbb_odBoxOk 15
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_28 :
    m9t07p_02bbb_odBoxOk 15
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_29 :
    m9t07p_02bbb_odBoxOk 15
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_30 :
    m9t07p_02bbb_odBoxOk 15
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_31 :
    m9t07p_02bbb_odBoxOk 15
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_32 :
    m9t07p_02bbb_odBoxOk 15
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_33 :
    m9t07p_02bbb_odBoxOk 15
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_34 :
    m9t07p_02bbb_odBoxOk 15
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_35 :
    m9t07p_02bbb_odBoxOk 15
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_36 :
    m9t07p_02bbb_odBoxOk 15
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od15_37 :
    m9t07p_02bbb_odBoxOk 15
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 15
      48 1 16 1 m9t07p_02bbb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od16_0 :
    m9t07p_02bbb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_1 :
    m9t07p_02bbb_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_2 :
    m9t07p_02bbb_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_3 :
    m9t07p_02bbb_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_4 :
    m9t07p_02bbb_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_5 :
    m9t07p_02bbb_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_6 :
    m9t07p_02bbb_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_7 :
    m9t07p_02bbb_odBoxOk 16
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_8 :
    m9t07p_02bbb_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_9 :
    m9t07p_02bbb_odBoxOk 16
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_10 :
    m9t07p_02bbb_odBoxOk 16
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_11 :
    m9t07p_02bbb_odBoxOk 16
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_12 :
    m9t07p_02bbb_odBoxOk 16
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_13 :
    m9t07p_02bbb_odBoxOk 16
      ⟨81, 82, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_14 :
    m9t07p_02bbb_odBoxOk 16
      ⟨41, 42, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_15 :
    m9t07p_02bbb_odBoxOk 16
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_16 :
    m9t07p_02bbb_odBoxOk 16
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_17 :
    m9t07p_02bbb_odBoxOk 16
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_18 :
    m9t07p_02bbb_odBoxOk 16
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_19 :
    m9t07p_02bbb_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_20 :
    m9t07p_02bbb_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_21 :
    m9t07p_02bbb_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_22 :
    m9t07p_02bbb_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_23 :
    m9t07p_02bbb_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_24 :
    m9t07p_02bbb_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_25 :
    m9t07p_02bbb_odBoxOk 16
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_26 :
    m9t07p_02bbb_odBoxOk 16
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_27 :
    m9t07p_02bbb_odBoxOk 16
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_28 :
    m9t07p_02bbb_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_29 :
    m9t07p_02bbb_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_30 :
    m9t07p_02bbb_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_31 :
    m9t07p_02bbb_odBoxOk 16
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_32 :
    m9t07p_02bbb_odBoxOk 16
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_33 :
    m9t07p_02bbb_odBoxOk 16
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_34 :
    m9t07p_02bbb_odBoxOk 16
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_35 :
    m9t07p_02bbb_odBoxOk 16
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_36 :
    m9t07p_02bbb_odBoxOk 16
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_37 :
    m9t07p_02bbb_odBoxOk 16
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_38 :
    m9t07p_02bbb_odBoxOk 16
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_39 :
    m9t07p_02bbb_odBoxOk 16
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_40 :
    m9t07p_02bbb_odBoxOk 16
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od16_41 :
    m9t07p_02bbb_odBoxOk 16
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 16
      48 1 17 1 m9t07p_02bbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od16_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od17_0 :
    m9t07p_02bbb_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_1 :
    m9t07p_02bbb_odBoxOk 17
      ⟨73, 74, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_2 :
    m9t07p_02bbb_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_3 :
    m9t07p_02bbb_odBoxOk 17
      ⟨75, 76, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_4 :
    m9t07p_02bbb_odBoxOk 17
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_5 :
    m9t07p_02bbb_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_6 :
    m9t07p_02bbb_odBoxOk 17
      ⟨39, 40, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_7 :
    m9t07p_02bbb_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_8 :
    m9t07p_02bbb_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_9 :
    m9t07p_02bbb_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_10 :
    m9t07p_02bbb_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_11 :
    m9t07p_02bbb_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_12 :
    m9t07p_02bbb_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_13 :
    m9t07p_02bbb_odBoxOk 17
      ⟨23, 24, 1, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_14 :
    m9t07p_02bbb_odBoxOk 17
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_15 :
    m9t07p_02bbb_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_16 :
    m9t07p_02bbb_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_17 :
    m9t07p_02bbb_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_18 :
    m9t07p_02bbb_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_19 :
    m9t07p_02bbb_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_20 :
    m9t07p_02bbb_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_21 :
    m9t07p_02bbb_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_22 :
    m9t07p_02bbb_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_23 :
    m9t07p_02bbb_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_24 :
    m9t07p_02bbb_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_25 :
    m9t07p_02bbb_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_26 :
    m9t07p_02bbb_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_27 :
    m9t07p_02bbb_odBoxOk 17
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_28 :
    m9t07p_02bbb_odBoxOk 17
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_29 :
    m9t07p_02bbb_odBoxOk 17
      ⟨39, 41, 1, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_30 :
    m9t07p_02bbb_odBoxOk 17
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_31 :
    m9t07p_02bbb_odBoxOk 17
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_32 :
    m9t07p_02bbb_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od17_33 :
    m9t07p_02bbb_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 17
      48 1 18 1 m9t07p_02bbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od18_0 :
    m9t07p_02bbb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_1 :
    m9t07p_02bbb_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_2 :
    m9t07p_02bbb_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_3 :
    m9t07p_02bbb_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_4 :
    m9t07p_02bbb_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_5 :
    m9t07p_02bbb_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_6 :
    m9t07p_02bbb_odBoxOk 18
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_7 :
    m9t07p_02bbb_odBoxOk 18
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_8 :
    m9t07p_02bbb_odBoxOk 18
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_9 :
    m9t07p_02bbb_odBoxOk 18
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_10 :
    m9t07p_02bbb_odBoxOk 18
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_11 :
    m9t07p_02bbb_odBoxOk 18
      ⟨44, 45, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_12 :
    m9t07p_02bbb_odBoxOk 18
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_13 :
    m9t07p_02bbb_odBoxOk 18
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_14 :
    m9t07p_02bbb_odBoxOk 18
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_15 :
    m9t07p_02bbb_odBoxOk 18
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_16 :
    m9t07p_02bbb_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_17 :
    m9t07p_02bbb_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_18 :
    m9t07p_02bbb_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_19 :
    m9t07p_02bbb_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_20 :
    m9t07p_02bbb_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_21 :
    m9t07p_02bbb_odBoxOk 18
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_22 :
    m9t07p_02bbb_odBoxOk 18
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_23 :
    m9t07p_02bbb_odBoxOk 18
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_24 :
    m9t07p_02bbb_odBoxOk 18
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_25 :
    m9t07p_02bbb_odBoxOk 18
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_26 :
    m9t07p_02bbb_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_27 :
    m9t07p_02bbb_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_28 :
    m9t07p_02bbb_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_29 :
    m9t07p_02bbb_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_30 :
    m9t07p_02bbb_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_31 :
    m9t07p_02bbb_odBoxOk 18
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_32 :
    m9t07p_02bbb_odBoxOk 18
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_33 :
    m9t07p_02bbb_odBoxOk 18
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_34 :
    m9t07p_02bbb_odBoxOk 18
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_35 :
    m9t07p_02bbb_odBoxOk 18
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_36 :
    m9t07p_02bbb_odBoxOk 18
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od18_37 :
    m9t07p_02bbb_odBoxOk 18
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 18
      48 1 19 1 m9t07p_02bbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od18_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od19_0 :
    m9t07p_02bbb_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_1 :
    m9t07p_02bbb_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_2 :
    m9t07p_02bbb_odBoxOk 19
      ⟨82, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_3 :
    m9t07p_02bbb_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_4 :
    m9t07p_02bbb_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_5 :
    m9t07p_02bbb_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_6 :
    m9t07p_02bbb_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_7 :
    m9t07p_02bbb_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_8 :
    m9t07p_02bbb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_9 :
    m9t07p_02bbb_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_10 :
    m9t07p_02bbb_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_11 :
    m9t07p_02bbb_odBoxOk 19
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_12 :
    m9t07p_02bbb_odBoxOk 19
      ⟨99, 103, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_13 :
    m9t07p_02bbb_odBoxOk 19
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_14 :
    m9t07p_02bbb_odBoxOk 19
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_15 :
    m9t07p_02bbb_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_16 :
    m9t07p_02bbb_odBoxOk 19
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_17 :
    m9t07p_02bbb_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_18 :
    m9t07p_02bbb_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_19 :
    m9t07p_02bbb_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_20 :
    m9t07p_02bbb_odBoxOk 19
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_21 :
    m9t07p_02bbb_odBoxOk 19
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_22 :
    m9t07p_02bbb_odBoxOk 19
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_23 :
    m9t07p_02bbb_odBoxOk 19
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_24 :
    m9t07p_02bbb_odBoxOk 19
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_25 :
    m9t07p_02bbb_odBoxOk 19
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_26 :
    m9t07p_02bbb_odBoxOk 19
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_27 :
    m9t07p_02bbb_odBoxOk 19
      ⟨159, 167, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_28 :
    m9t07p_02bbb_odBoxOk 19
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_29 :
    m9t07p_02bbb_odBoxOk 19
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od19_30 :
    m9t07p_02bbb_odBoxOk 19
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 19
      48 1 20 1 m9t07p_02bbb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od19_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od20_0 :
    m9t07p_02bbb_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_1 :
    m9t07p_02bbb_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_2 :
    m9t07p_02bbb_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_3 :
    m9t07p_02bbb_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_4 :
    m9t07p_02bbb_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_5 :
    m9t07p_02bbb_odBoxOk 20
      ⟨89, 91, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_6 :
    m9t07p_02bbb_odBoxOk 20
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_7 :
    m9t07p_02bbb_odBoxOk 20
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_8 :
    m9t07p_02bbb_odBoxOk 20
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_9 :
    m9t07p_02bbb_odBoxOk 20
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_10 :
    m9t07p_02bbb_odBoxOk 20
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_11 :
    m9t07p_02bbb_odBoxOk 20
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_12 :
    m9t07p_02bbb_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_13 :
    m9t07p_02bbb_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_14 :
    m9t07p_02bbb_odBoxOk 20
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_15 :
    m9t07p_02bbb_odBoxOk 20
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_16 :
    m9t07p_02bbb_odBoxOk 20
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_17 :
    m9t07p_02bbb_odBoxOk 20
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_18 :
    m9t07p_02bbb_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_19 :
    m9t07p_02bbb_odBoxOk 20
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_20 :
    m9t07p_02bbb_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_21 :
    m9t07p_02bbb_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_22 :
    m9t07p_02bbb_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_23 :
    m9t07p_02bbb_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_24 :
    m9t07p_02bbb_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_25 :
    m9t07p_02bbb_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_26 :
    m9t07p_02bbb_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_27 :
    m9t07p_02bbb_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_28 :
    m9t07p_02bbb_odBoxOk 20
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_29 :
    m9t07p_02bbb_odBoxOk 20
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_30 :
    m9t07p_02bbb_odBoxOk 20
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_31 :
    m9t07p_02bbb_odBoxOk 20
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od20_32 :
    m9t07p_02bbb_odBoxOk 20
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 20
      48 1 21 1 m9t07p_02bbb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od20_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od21_0 :
    m9t07p_02bbb_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_1 :
    m9t07p_02bbb_odBoxOk 21
      ⟨89, 90, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_2 :
    m9t07p_02bbb_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_3 :
    m9t07p_02bbb_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_4 :
    m9t07p_02bbb_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_5 :
    m9t07p_02bbb_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_6 :
    m9t07p_02bbb_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_7 :
    m9t07p_02bbb_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_8 :
    m9t07p_02bbb_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_9 :
    m9t07p_02bbb_odBoxOk 21
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_10 :
    m9t07p_02bbb_odBoxOk 21
      ⟨26, 27, 1, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_11 :
    m9t07p_02bbb_odBoxOk 21
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_12 :
    m9t07p_02bbb_odBoxOk 21
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_13 :
    m9t07p_02bbb_odBoxOk 21
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_14 :
    m9t07p_02bbb_odBoxOk 21
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_15 :
    m9t07p_02bbb_odBoxOk 21
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_16 :
    m9t07p_02bbb_odBoxOk 21
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_17 :
    m9t07p_02bbb_odBoxOk 21
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_18 :
    m9t07p_02bbb_odBoxOk 21
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_19 :
    m9t07p_02bbb_odBoxOk 21
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_20 :
    m9t07p_02bbb_odBoxOk 21
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_21 :
    m9t07p_02bbb_odBoxOk 21
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_22 :
    m9t07p_02bbb_odBoxOk 21
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_23 :
    m9t07p_02bbb_odBoxOk 21
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_24 :
    m9t07p_02bbb_odBoxOk 21
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_25 :
    m9t07p_02bbb_odBoxOk 21
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_26 :
    m9t07p_02bbb_odBoxOk 21
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_27 :
    m9t07p_02bbb_odBoxOk 21
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od21_28 :
    m9t07p_02bbb_odBoxOk 21
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 21
      48 1 22 1 m9t07p_02bbb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od21_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_02bbb_od22_0 :
    m9t07p_02bbb_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_1 :
    m9t07p_02bbb_odBoxOk 22
      ⟨93, 94, 4, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_2 :
    m9t07p_02bbb_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_3 :
    m9t07p_02bbb_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_4 :
    m9t07p_02bbb_odBoxOk 22
      ⟨48, 49, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_5 :
    m9t07p_02bbb_odBoxOk 22
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_6 :
    m9t07p_02bbb_odBoxOk 22
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_7 :
    m9t07p_02bbb_odBoxOk 22
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_8 :
    m9t07p_02bbb_odBoxOk 22
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_9 :
    m9t07p_02bbb_odBoxOk 22
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_10 :
    m9t07p_02bbb_odBoxOk 22
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_11 :
    m9t07p_02bbb_odBoxOk 22
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_12 :
    m9t07p_02bbb_odBoxOk 22
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_13 :
    m9t07p_02bbb_odBoxOk 22
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_14 :
    m9t07p_02bbb_odBoxOk 22
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_15 :
    m9t07p_02bbb_odBoxOk 22
      ⟨59, 61, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_16 :
    m9t07p_02bbb_odBoxOk 22
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_17 :
    m9t07p_02bbb_odBoxOk 22
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_18 :
    m9t07p_02bbb_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_19 :
    m9t07p_02bbb_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_20 :
    m9t07p_02bbb_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_21 :
    m9t07p_02bbb_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_22 :
    m9t07p_02bbb_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_23 :
    m9t07p_02bbb_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_24 :
    m9t07p_02bbb_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_25 :
    m9t07p_02bbb_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_26 :
    m9t07p_02bbb_odBoxOk 22
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_27 :
    m9t07p_02bbb_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_28 :
    m9t07p_02bbb_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbb_od22_29 :
    m9t07p_02bbb_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_02bbb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbb_pPos m9t07p_02bbb_pNeg m9t07p_02bbb_pPosCol m9t07p_02bbb_pNegCol
      2067 2068 5587 5588 4000 22
      48 1 23 1 m9t07p_02bbb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbb_od22_29 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
