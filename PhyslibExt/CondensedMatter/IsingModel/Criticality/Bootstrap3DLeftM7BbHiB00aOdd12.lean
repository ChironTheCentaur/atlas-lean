/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB00aCore

/-!
# Mixed Odd Chunk 12 for `[0.512,0.5135]x[1.36875,1.370625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..18]` for `m7bbhb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_00a_od15_0 :
    m7bbhb_00a_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_1 :
    m7bbhb_00a_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_2 :
    m7bbhb_00a_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_3 :
    m7bbhb_00a_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_4 :
    m7bbhb_00a_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_5 :
    m7bbhb_00a_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_6 :
    m7bbhb_00a_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_7 :
    m7bbhb_00a_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_8 :
    m7bbhb_00a_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_9 :
    m7bbhb_00a_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_10 :
    m7bbhb_00a_odBoxOk 15
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_11 :
    m7bbhb_00a_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_12 :
    m7bbhb_00a_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_13 :
    m7bbhb_00a_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_14 :
    m7bbhb_00a_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_15 :
    m7bbhb_00a_odBoxOk 15
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_16 :
    m7bbhb_00a_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_17 :
    m7bbhb_00a_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_18 :
    m7bbhb_00a_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_19 :
    m7bbhb_00a_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_20 :
    m7bbhb_00a_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_21 :
    m7bbhb_00a_odBoxOk 15
      ⟨24, 25, 1, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_22 :
    m7bbhb_00a_odBoxOk 15
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_23 :
    m7bbhb_00a_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_24 :
    m7bbhb_00a_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_25 :
    m7bbhb_00a_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_26 :
    m7bbhb_00a_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_27 :
    m7bbhb_00a_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_28 :
    m7bbhb_00a_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_29 :
    m7bbhb_00a_odBoxOk 15
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_30 :
    m7bbhb_00a_odBoxOk 15
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_31 :
    m7bbhb_00a_odBoxOk 15
      ⟨34, 36, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_32 :
    m7bbhb_00a_odBoxOk 15
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_33 :
    m7bbhb_00a_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_34 :
    m7bbhb_00a_odBoxOk 15
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_35 :
    m7bbhb_00a_odBoxOk 15
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_36 :
    m7bbhb_00a_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od15_37 :
    m7bbhb_00a_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_00a_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 15
      48 1 16 1 m7bbhb_00a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhb_00a_od16_0 :
    m7bbhb_00a_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_1 :
    m7bbhb_00a_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_2 :
    m7bbhb_00a_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_3 :
    m7bbhb_00a_odBoxOk 16
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_4 :
    m7bbhb_00a_odBoxOk 16
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_5 :
    m7bbhb_00a_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_6 :
    m7bbhb_00a_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_7 :
    m7bbhb_00a_odBoxOk 16
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_8 :
    m7bbhb_00a_odBoxOk 16
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_9 :
    m7bbhb_00a_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_10 :
    m7bbhb_00a_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_11 :
    m7bbhb_00a_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_12 :
    m7bbhb_00a_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_13 :
    m7bbhb_00a_odBoxOk 16
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_14 :
    m7bbhb_00a_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_15 :
    m7bbhb_00a_odBoxOk 16
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_16 :
    m7bbhb_00a_odBoxOk 16
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_17 :
    m7bbhb_00a_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_18 :
    m7bbhb_00a_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_19 :
    m7bbhb_00a_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_20 :
    m7bbhb_00a_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_21 :
    m7bbhb_00a_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_22 :
    m7bbhb_00a_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_23 :
    m7bbhb_00a_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_24 :
    m7bbhb_00a_odBoxOk 16
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_25 :
    m7bbhb_00a_odBoxOk 16
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_26 :
    m7bbhb_00a_odBoxOk 16
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_27 :
    m7bbhb_00a_odBoxOk 16
      ⟨73, 77, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_28 :
    m7bbhb_00a_odBoxOk 16
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_29 :
    m7bbhb_00a_odBoxOk 16
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_30 :
    m7bbhb_00a_odBoxOk 16
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_31 :
    m7bbhb_00a_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od16_32 :
    m7bbhb_00a_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_00a_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 16
      48 1 17 1 m7bbhb_00a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od16_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhb_00a_od17_0 :
    m7bbhb_00a_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_1 :
    m7bbhb_00a_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_2 :
    m7bbhb_00a_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_3 :
    m7bbhb_00a_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_4 :
    m7bbhb_00a_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_5 :
    m7bbhb_00a_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_6 :
    m7bbhb_00a_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_7 :
    m7bbhb_00a_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_8 :
    m7bbhb_00a_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_9 :
    m7bbhb_00a_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_10 :
    m7bbhb_00a_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_11 :
    m7bbhb_00a_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_12 :
    m7bbhb_00a_odBoxOk 17
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_13 :
    m7bbhb_00a_odBoxOk 17
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_14 :
    m7bbhb_00a_odBoxOk 17
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_15 :
    m7bbhb_00a_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_16 :
    m7bbhb_00a_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_17 :
    m7bbhb_00a_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_18 :
    m7bbhb_00a_odBoxOk 17
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_19 :
    m7bbhb_00a_odBoxOk 17
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_20 :
    m7bbhb_00a_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_21 :
    m7bbhb_00a_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_22 :
    m7bbhb_00a_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_23 :
    m7bbhb_00a_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_24 :
    m7bbhb_00a_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_25 :
    m7bbhb_00a_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_26 :
    m7bbhb_00a_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_27 :
    m7bbhb_00a_odBoxOk 17
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_28 :
    m7bbhb_00a_odBoxOk 17
      ⟨143, 151, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_29 :
    m7bbhb_00a_odBoxOk 17
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_30 :
    m7bbhb_00a_odBoxOk 17
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_31 :
    m7bbhb_00a_odBoxOk 17
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_32 :
    m7bbhb_00a_odBoxOk 17
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od17_33 :
    m7bbhb_00a_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_00a_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 17
      48 1 18 1 m7bbhb_00a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbhb_00a_od18_0 :
    m7bbhb_00a_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_1 :
    m7bbhb_00a_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_2 :
    m7bbhb_00a_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_3 :
    m7bbhb_00a_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_4 :
    m7bbhb_00a_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_5 :
    m7bbhb_00a_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_6 :
    m7bbhb_00a_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_7 :
    m7bbhb_00a_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_8 :
    m7bbhb_00a_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_9 :
    m7bbhb_00a_odBoxOk 18
      ⟨95, 99, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_10 :
    m7bbhb_00a_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_11 :
    m7bbhb_00a_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_12 :
    m7bbhb_00a_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_13 :
    m7bbhb_00a_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_14 :
    m7bbhb_00a_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_15 :
    m7bbhb_00a_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_16 :
    m7bbhb_00a_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_17 :
    m7bbhb_00a_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_18 :
    m7bbhb_00a_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_19 :
    m7bbhb_00a_odBoxOk 18
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_20 :
    m7bbhb_00a_odBoxOk 18
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_21 :
    m7bbhb_00a_odBoxOk 18
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_22 :
    m7bbhb_00a_odBoxOk 18
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_23 :
    m7bbhb_00a_odBoxOk 18
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_24 :
    m7bbhb_00a_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_25 :
    m7bbhb_00a_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od18_26 :
    m7bbhb_00a_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_00a_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 18
      48 1 19 1 m7bbhb_00a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od18_26 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
