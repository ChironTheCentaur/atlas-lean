/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..22]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od14_0 :
    m9t09_04bbabb_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_1 :
    m9t09_04bbabb_odBoxOk 14
      ⟨61, 62, 4, 33, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_2 :
    m9t09_04bbabb_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_3 :
    m9t09_04bbabb_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_4 :
    m9t09_04bbabb_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_5 :
    m9t09_04bbabb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_6 :
    m9t09_04bbabb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_7 :
    m9t09_04bbabb_odBoxOk 14
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_8 :
    m9t09_04bbabb_odBoxOk 14
      ⟨34, 35, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_9 :
    m9t09_04bbabb_odBoxOk 14
      ⟨35, 36, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_10 :
    m9t09_04bbabb_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_11 :
    m9t09_04bbabb_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_12 :
    m9t09_04bbabb_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_13 :
    m9t09_04bbabb_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_14 :
    m9t09_04bbabb_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_15 :
    m9t09_04bbabb_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_16 :
    m9t09_04bbabb_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_17 :
    m9t09_04bbabb_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_18 :
    m9t09_04bbabb_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_19 :
    m9t09_04bbabb_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_20 :
    m9t09_04bbabb_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_21 :
    m9t09_04bbabb_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_22 :
    m9t09_04bbabb_odBoxOk 14
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_23 :
    m9t09_04bbabb_odBoxOk 14
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_24 :
    m9t09_04bbabb_odBoxOk 14
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_25 :
    m9t09_04bbabb_odBoxOk 14
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_26 :
    m9t09_04bbabb_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_27 :
    m9t09_04bbabb_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_28 :
    m9t09_04bbabb_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_29 :
    m9t09_04bbabb_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_30 :
    m9t09_04bbabb_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_31 :
    m9t09_04bbabb_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_32 :
    m9t09_04bbabb_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_33 :
    m9t09_04bbabb_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_34 :
    m9t09_04bbabb_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_35 :
    m9t09_04bbabb_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_36 :
    m9t09_04bbabb_odBoxOk 14
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_37 :
    m9t09_04bbabb_odBoxOk 14
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_38 :
    m9t09_04bbabb_odBoxOk 14
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_39 :
    m9t09_04bbabb_odBoxOk 14
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od14_40 :
    m9t09_04bbabb_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 14
      48 1 15 1 m9t09_04bbabb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od14_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od15_0 :
    m9t09_04bbabb_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_1 :
    m9t09_04bbabb_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_2 :
    m9t09_04bbabb_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_3 :
    m9t09_04bbabb_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_4 :
    m9t09_04bbabb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_5 :
    m9t09_04bbabb_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_6 :
    m9t09_04bbabb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_7 :
    m9t09_04bbabb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_8 :
    m9t09_04bbabb_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_9 :
    m9t09_04bbabb_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_10 :
    m9t09_04bbabb_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_11 :
    m9t09_04bbabb_odBoxOk 15
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_12 :
    m9t09_04bbabb_odBoxOk 15
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_13 :
    m9t09_04bbabb_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_14 :
    m9t09_04bbabb_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_15 :
    m9t09_04bbabb_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_16 :
    m9t09_04bbabb_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_17 :
    m9t09_04bbabb_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_18 :
    m9t09_04bbabb_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_19 :
    m9t09_04bbabb_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_20 :
    m9t09_04bbabb_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_21 :
    m9t09_04bbabb_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_22 :
    m9t09_04bbabb_odBoxOk 15
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_23 :
    m9t09_04bbabb_odBoxOk 15
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_24 :
    m9t09_04bbabb_odBoxOk 15
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_25 :
    m9t09_04bbabb_odBoxOk 15
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_26 :
    m9t09_04bbabb_odBoxOk 15
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_27 :
    m9t09_04bbabb_odBoxOk 15
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_28 :
    m9t09_04bbabb_odBoxOk 15
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_29 :
    m9t09_04bbabb_odBoxOk 15
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_30 :
    m9t09_04bbabb_odBoxOk 15
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_31 :
    m9t09_04bbabb_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_32 :
    m9t09_04bbabb_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_33 :
    m9t09_04bbabb_odBoxOk 15
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_34 :
    m9t09_04bbabb_odBoxOk 15
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_35 :
    m9t09_04bbabb_odBoxOk 15
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_36 :
    m9t09_04bbabb_odBoxOk 15
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_37 :
    m9t09_04bbabb_odBoxOk 15
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_38 :
    m9t09_04bbabb_odBoxOk 15
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_39 :
    m9t09_04bbabb_odBoxOk 15
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_40 :
    m9t09_04bbabb_odBoxOk 15
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_41 :
    m9t09_04bbabb_odBoxOk 15
      ⟨81, 85, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_42 :
    m9t09_04bbabb_odBoxOk 15
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_43 :
    m9t09_04bbabb_odBoxOk 15
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od15_44 :
    m9t09_04bbabb_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 15
      48 1 16 1 m9t09_04bbabb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od15_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od16_0 :
    m9t09_04bbabb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_1 :
    m9t09_04bbabb_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_2 :
    m9t09_04bbabb_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_3 :
    m9t09_04bbabb_odBoxOk 16
      ⟨71, 73, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_4 :
    m9t09_04bbabb_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_5 :
    m9t09_04bbabb_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_6 :
    m9t09_04bbabb_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_7 :
    m9t09_04bbabb_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_8 :
    m9t09_04bbabb_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_9 :
    m9t09_04bbabb_odBoxOk 16
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_10 :
    m9t09_04bbabb_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_11 :
    m9t09_04bbabb_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_12 :
    m9t09_04bbabb_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_13 :
    m9t09_04bbabb_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_14 :
    m9t09_04bbabb_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_15 :
    m9t09_04bbabb_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_16 :
    m9t09_04bbabb_odBoxOk 16
      ⟨97, 101, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_17 :
    m9t09_04bbabb_odBoxOk 16
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_18 :
    m9t09_04bbabb_odBoxOk 16
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_19 :
    m9t09_04bbabb_odBoxOk 16
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_20 :
    m9t09_04bbabb_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_21 :
    m9t09_04bbabb_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_22 :
    m9t09_04bbabb_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_23 :
    m9t09_04bbabb_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_24 :
    m9t09_04bbabb_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_25 :
    m9t09_04bbabb_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_26 :
    m9t09_04bbabb_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_27 :
    m9t09_04bbabb_odBoxOk 16
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_28 :
    m9t09_04bbabb_odBoxOk 16
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_29 :
    m9t09_04bbabb_odBoxOk 16
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_30 :
    m9t09_04bbabb_odBoxOk 16
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_31 :
    m9t09_04bbabb_odBoxOk 16
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_32 :
    m9t09_04bbabb_odBoxOk 16
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_33 :
    m9t09_04bbabb_odBoxOk 16
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od16_34 :
    m9t09_04bbabb_odBoxOk 16
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 16
      48 1 17 1 m9t09_04bbabb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od16_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od17_0 :
    m9t09_04bbabb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_1 :
    m9t09_04bbabb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_2 :
    m9t09_04bbabb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_3 :
    m9t09_04bbabb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_4 :
    m9t09_04bbabb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_5 :
    m9t09_04bbabb_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_6 :
    m9t09_04bbabb_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_7 :
    m9t09_04bbabb_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_8 :
    m9t09_04bbabb_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_9 :
    m9t09_04bbabb_odBoxOk 17
      ⟨81, 83, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_10 :
    m9t09_04bbabb_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_11 :
    m9t09_04bbabb_odBoxOk 17
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_12 :
    m9t09_04bbabb_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_13 :
    m9t09_04bbabb_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_14 :
    m9t09_04bbabb_odBoxOk 17
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_15 :
    m9t09_04bbabb_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_16 :
    m9t09_04bbabb_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_17 :
    m9t09_04bbabb_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_18 :
    m9t09_04bbabb_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_19 :
    m9t09_04bbabb_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_20 :
    m9t09_04bbabb_odBoxOk 17
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_21 :
    m9t09_04bbabb_odBoxOk 17
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_22 :
    m9t09_04bbabb_odBoxOk 17
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_23 :
    m9t09_04bbabb_odBoxOk 17
      ⟨109, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_24 :
    m9t09_04bbabb_odBoxOk 17
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_25 :
    m9t09_04bbabb_odBoxOk 17
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_26 :
    m9t09_04bbabb_odBoxOk 17
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_27 :
    m9t09_04bbabb_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_28 :
    m9t09_04bbabb_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_29 :
    m9t09_04bbabb_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_30 :
    m9t09_04bbabb_odBoxOk 17
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_31 :
    m9t09_04bbabb_odBoxOk 17
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_32 :
    m9t09_04bbabb_odBoxOk 17
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_33 :
    m9t09_04bbabb_odBoxOk 17
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_34 :
    m9t09_04bbabb_odBoxOk 17
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_35 :
    m9t09_04bbabb_odBoxOk 17
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_36 :
    m9t09_04bbabb_odBoxOk 17
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_37 :
    m9t09_04bbabb_odBoxOk 17
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_38 :
    m9t09_04bbabb_odBoxOk 17
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_39 :
    m9t09_04bbabb_odBoxOk 17
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od17_40 :
    m9t09_04bbabb_odBoxOk 17
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 17
      48 1 18 1 m9t09_04bbabb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od17_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od18_0 :
    m9t09_04bbabb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_1 :
    m9t09_04bbabb_odBoxOk 18
      ⟨77, 79, 4, 29, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_2 :
    m9t09_04bbabb_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_3 :
    m9t09_04bbabb_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_4 :
    m9t09_04bbabb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_5 :
    m9t09_04bbabb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_6 :
    m9t09_04bbabb_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_7 :
    m9t09_04bbabb_odBoxOk 18
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_8 :
    m9t09_04bbabb_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_9 :
    m9t09_04bbabb_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_10 :
    m9t09_04bbabb_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_11 :
    m9t09_04bbabb_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_12 :
    m9t09_04bbabb_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_13 :
    m9t09_04bbabb_odBoxOk 18
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_14 :
    m9t09_04bbabb_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_15 :
    m9t09_04bbabb_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_16 :
    m9t09_04bbabb_odBoxOk 18
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_17 :
    m9t09_04bbabb_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_18 :
    m9t09_04bbabb_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_19 :
    m9t09_04bbabb_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_20 :
    m9t09_04bbabb_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_21 :
    m9t09_04bbabb_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_22 :
    m9t09_04bbabb_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_23 :
    m9t09_04bbabb_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_24 :
    m9t09_04bbabb_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_25 :
    m9t09_04bbabb_odBoxOk 18
      ⟨149, 157, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_26 :
    m9t09_04bbabb_odBoxOk 18
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_27 :
    m9t09_04bbabb_odBoxOk 18
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_28 :
    m9t09_04bbabb_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_29 :
    m9t09_04bbabb_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od18_30 :
    m9t09_04bbabb_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 18
      48 1 19 1 m9t09_04bbabb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od18_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od19_0 :
    m9t09_04bbabb_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_1 :
    m9t09_04bbabb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_2 :
    m9t09_04bbabb_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_3 :
    m9t09_04bbabb_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_4 :
    m9t09_04bbabb_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_5 :
    m9t09_04bbabb_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_6 :
    m9t09_04bbabb_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_7 :
    m9t09_04bbabb_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_8 :
    m9t09_04bbabb_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_9 :
    m9t09_04bbabb_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_10 :
    m9t09_04bbabb_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_11 :
    m9t09_04bbabb_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_12 :
    m9t09_04bbabb_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_13 :
    m9t09_04bbabb_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_14 :
    m9t09_04bbabb_odBoxOk 19
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_15 :
    m9t09_04bbabb_odBoxOk 19
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_16 :
    m9t09_04bbabb_odBoxOk 19
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_17 :
    m9t09_04bbabb_odBoxOk 19
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_18 :
    m9t09_04bbabb_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_19 :
    m9t09_04bbabb_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_20 :
    m9t09_04bbabb_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_21 :
    m9t09_04bbabb_odBoxOk 19
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_22 :
    m9t09_04bbabb_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_23 :
    m9t09_04bbabb_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_24 :
    m9t09_04bbabb_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_25 :
    m9t09_04bbabb_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_26 :
    m9t09_04bbabb_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_27 :
    m9t09_04bbabb_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_28 :
    m9t09_04bbabb_odBoxOk 19
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_29 :
    m9t09_04bbabb_odBoxOk 19
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_30 :
    m9t09_04bbabb_odBoxOk 19
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_31 :
    m9t09_04bbabb_odBoxOk 19
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_32 :
    m9t09_04bbabb_odBoxOk 19
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_33 :
    m9t09_04bbabb_odBoxOk 19
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od19_34 :
    m9t09_04bbabb_odBoxOk 19
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 19
      48 1 20 1 m9t09_04bbabb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od19_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od20_0 :
    m9t09_04bbabb_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_1 :
    m9t09_04bbabb_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_2 :
    m9t09_04bbabb_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_3 :
    m9t09_04bbabb_odBoxOk 20
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_4 :
    m9t09_04bbabb_odBoxOk 20
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_5 :
    m9t09_04bbabb_odBoxOk 20
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_6 :
    m9t09_04bbabb_odBoxOk 20
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_7 :
    m9t09_04bbabb_odBoxOk 20
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_8 :
    m9t09_04bbabb_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_9 :
    m9t09_04bbabb_odBoxOk 20
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_10 :
    m9t09_04bbabb_odBoxOk 20
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_11 :
    m9t09_04bbabb_odBoxOk 20
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_12 :
    m9t09_04bbabb_odBoxOk 20
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_13 :
    m9t09_04bbabb_odBoxOk 20
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_14 :
    m9t09_04bbabb_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_15 :
    m9t09_04bbabb_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_16 :
    m9t09_04bbabb_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_17 :
    m9t09_04bbabb_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_18 :
    m9t09_04bbabb_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_19 :
    m9t09_04bbabb_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_20 :
    m9t09_04bbabb_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_21 :
    m9t09_04bbabb_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_22 :
    m9t09_04bbabb_odBoxOk 20
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_23 :
    m9t09_04bbabb_odBoxOk 20
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_24 :
    m9t09_04bbabb_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_25 :
    m9t09_04bbabb_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od20_26 :
    m9t09_04bbabb_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 20
      48 1 21 1 m9t09_04bbabb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od20_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od21_0 :
    m9t09_04bbabb_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_1 :
    m9t09_04bbabb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_2 :
    m9t09_04bbabb_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_3 :
    m9t09_04bbabb_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_4 :
    m9t09_04bbabb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_5 :
    m9t09_04bbabb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_6 :
    m9t09_04bbabb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_7 :
    m9t09_04bbabb_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_8 :
    m9t09_04bbabb_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_9 :
    m9t09_04bbabb_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_10 :
    m9t09_04bbabb_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_11 :
    m9t09_04bbabb_odBoxOk 21
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_12 :
    m9t09_04bbabb_odBoxOk 21
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_13 :
    m9t09_04bbabb_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_14 :
    m9t09_04bbabb_odBoxOk 21
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_15 :
    m9t09_04bbabb_odBoxOk 21
      ⟨117, 121, 4, 19, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_16 :
    m9t09_04bbabb_odBoxOk 21
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_17 :
    m9t09_04bbabb_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_18 :
    m9t09_04bbabb_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_19 :
    m9t09_04bbabb_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_20 :
    m9t09_04bbabb_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_21 :
    m9t09_04bbabb_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_22 :
    m9t09_04bbabb_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_23 :
    m9t09_04bbabb_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_24 :
    m9t09_04bbabb_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_25 :
    m9t09_04bbabb_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_26 :
    m9t09_04bbabb_odBoxOk 21
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_27 :
    m9t09_04bbabb_odBoxOk 21
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_28 :
    m9t09_04bbabb_odBoxOk 21
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_29 :
    m9t09_04bbabb_odBoxOk 21
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_30 :
    m9t09_04bbabb_odBoxOk 21
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od21_31 :
    m9t09_04bbabb_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 21
      48 1 22 1 m9t09_04bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od21_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbabb_od22_0 :
    m9t09_04bbabb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_1 :
    m9t09_04bbabb_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_2 :
    m9t09_04bbabb_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_3 :
    m9t09_04bbabb_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_4 :
    m9t09_04bbabb_odBoxOk 22
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_5 :
    m9t09_04bbabb_odBoxOk 22
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_6 :
    m9t09_04bbabb_odBoxOk 22
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_7 :
    m9t09_04bbabb_odBoxOk 22
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_8 :
    m9t09_04bbabb_odBoxOk 22
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_9 :
    m9t09_04bbabb_odBoxOk 22
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_10 :
    m9t09_04bbabb_odBoxOk 22
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_11 :
    m9t09_04bbabb_odBoxOk 22
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_12 :
    m9t09_04bbabb_odBoxOk 22
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_13 :
    m9t09_04bbabb_odBoxOk 22
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_14 :
    m9t09_04bbabb_odBoxOk 22
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_15 :
    m9t09_04bbabb_odBoxOk 22
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_16 :
    m9t09_04bbabb_odBoxOk 22
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_17 :
    m9t09_04bbabb_odBoxOk 22
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_18 :
    m9t09_04bbabb_odBoxOk 22
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_19 :
    m9t09_04bbabb_odBoxOk 22
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_20 :
    m9t09_04bbabb_odBoxOk 22
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_21 :
    m9t09_04bbabb_odBoxOk 22
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_22 :
    m9t09_04bbabb_odBoxOk 22
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od22_23 :
    m9t09_04bbabb_odBoxOk 22
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t09_04bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 22
      48 1 23 1 m9t09_04bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od22_23 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
