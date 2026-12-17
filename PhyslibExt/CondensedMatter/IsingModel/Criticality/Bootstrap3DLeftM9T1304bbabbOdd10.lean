/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbabbCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.408125,1.40825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..27]` for `m9t13_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04bbabb_od12_0 :
    m9t13_04bbabb_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_1 :
    m9t13_04bbabb_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_2 :
    m9t13_04bbabb_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_3 :
    m9t13_04bbabb_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_4 :
    m9t13_04bbabb_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_5 :
    m9t13_04bbabb_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_6 :
    m9t13_04bbabb_odBoxOk 12
      ⟨29, 30, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_7 :
    m9t13_04bbabb_odBoxOk 12
      ⟨30, 31, 2, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_8 :
    m9t13_04bbabb_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_9 :
    m9t13_04bbabb_odBoxOk 12
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_10 :
    m9t13_04bbabb_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_11 :
    m9t13_04bbabb_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_12 :
    m9t13_04bbabb_odBoxOk 12
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_13 :
    m9t13_04bbabb_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_14 :
    m9t13_04bbabb_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_15 :
    m9t13_04bbabb_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_16 :
    m9t13_04bbabb_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_17 :
    m9t13_04bbabb_odBoxOk 12
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_18 :
    m9t13_04bbabb_odBoxOk 12
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_19 :
    m9t13_04bbabb_odBoxOk 12
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_20 :
    m9t13_04bbabb_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_21 :
    m9t13_04bbabb_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_22 :
    m9t13_04bbabb_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_23 :
    m9t13_04bbabb_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_24 :
    m9t13_04bbabb_odBoxOk 12
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_25 :
    m9t13_04bbabb_odBoxOk 12
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_26 :
    m9t13_04bbabb_odBoxOk 12
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_27 :
    m9t13_04bbabb_odBoxOk 12
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_28 :
    m9t13_04bbabb_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_29 :
    m9t13_04bbabb_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_30 :
    m9t13_04bbabb_odBoxOk 12
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_31 :
    m9t13_04bbabb_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_32 :
    m9t13_04bbabb_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od12_33 :
    m9t13_04bbabb_odBoxOk 12
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 12
      48 1 13 1 m9t13_04bbabb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od12_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od13_0 :
    m9t13_04bbabb_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_1 :
    m9t13_04bbabb_odBoxOk 13
      ⟨57, 59, 4, 34, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_2 :
    m9t13_04bbabb_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_3 :
    m9t13_04bbabb_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_4 :
    m9t13_04bbabb_odBoxOk 13
      ⟨61, 63, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_5 :
    m9t13_04bbabb_odBoxOk 13
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_6 :
    m9t13_04bbabb_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_7 :
    m9t13_04bbabb_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_8 :
    m9t13_04bbabb_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_9 :
    m9t13_04bbabb_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_10 :
    m9t13_04bbabb_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_11 :
    m9t13_04bbabb_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_12 :
    m9t13_04bbabb_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_13 :
    m9t13_04bbabb_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_14 :
    m9t13_04bbabb_odBoxOk 13
      ⟨81, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_15 :
    m9t13_04bbabb_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_16 :
    m9t13_04bbabb_odBoxOk 13
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_17 :
    m9t13_04bbabb_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_18 :
    m9t13_04bbabb_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_19 :
    m9t13_04bbabb_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_20 :
    m9t13_04bbabb_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_21 :
    m9t13_04bbabb_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_22 :
    m9t13_04bbabb_odBoxOk 13
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_23 :
    m9t13_04bbabb_odBoxOk 13
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_24 :
    m9t13_04bbabb_odBoxOk 13
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_25 :
    m9t13_04bbabb_odBoxOk 13
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_26 :
    m9t13_04bbabb_odBoxOk 13
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_27 :
    m9t13_04bbabb_odBoxOk 13
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_28 :
    m9t13_04bbabb_odBoxOk 13
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_29 :
    m9t13_04bbabb_odBoxOk 13
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od13_30 :
    m9t13_04bbabb_odBoxOk 13
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 13
      48 1 14 1 m9t13_04bbabb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od14_0 :
    m9t13_04bbabb_odBoxOk 14
      ⟨30, 31, 2, 33, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_1 :
    m9t13_04bbabb_odBoxOk 14
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_2 :
    m9t13_04bbabb_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_3 :
    m9t13_04bbabb_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_4 :
    m9t13_04bbabb_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_5 :
    m9t13_04bbabb_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_6 :
    m9t13_04bbabb_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_7 :
    m9t13_04bbabb_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_8 :
    m9t13_04bbabb_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_9 :
    m9t13_04bbabb_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_10 :
    m9t13_04bbabb_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_11 :
    m9t13_04bbabb_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_12 :
    m9t13_04bbabb_odBoxOk 14
      ⟨83, 87, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_13 :
    m9t13_04bbabb_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_14 :
    m9t13_04bbabb_odBoxOk 14
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_15 :
    m9t13_04bbabb_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_16 :
    m9t13_04bbabb_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_17 :
    m9t13_04bbabb_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_18 :
    m9t13_04bbabb_odBoxOk 14
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_19 :
    m9t13_04bbabb_odBoxOk 14
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_20 :
    m9t13_04bbabb_odBoxOk 14
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_21 :
    m9t13_04bbabb_odBoxOk 14
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_22 :
    m9t13_04bbabb_odBoxOk 14
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_23 :
    m9t13_04bbabb_odBoxOk 14
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_24 :
    m9t13_04bbabb_odBoxOk 14
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_25 :
    m9t13_04bbabb_odBoxOk 14
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_26 :
    m9t13_04bbabb_odBoxOk 14
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_27 :
    m9t13_04bbabb_odBoxOk 14
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_28 :
    m9t13_04bbabb_odBoxOk 14
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od14_29 :
    m9t13_04bbabb_odBoxOk 14
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 14
      48 1 15 1 m9t13_04bbabb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od14_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od15_0 :
    m9t13_04bbabb_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_1 :
    m9t13_04bbabb_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_2 :
    m9t13_04bbabb_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_3 :
    m9t13_04bbabb_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_4 :
    m9t13_04bbabb_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_5 :
    m9t13_04bbabb_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_6 :
    m9t13_04bbabb_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_7 :
    m9t13_04bbabb_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_8 :
    m9t13_04bbabb_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_9 :
    m9t13_04bbabb_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_10 :
    m9t13_04bbabb_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_11 :
    m9t13_04bbabb_odBoxOk 15
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_12 :
    m9t13_04bbabb_odBoxOk 15
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_13 :
    m9t13_04bbabb_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_14 :
    m9t13_04bbabb_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_15 :
    m9t13_04bbabb_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_16 :
    m9t13_04bbabb_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_17 :
    m9t13_04bbabb_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_18 :
    m9t13_04bbabb_odBoxOk 15
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_19 :
    m9t13_04bbabb_odBoxOk 15
      ⟨117, 125, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_20 :
    m9t13_04bbabb_odBoxOk 15
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_21 :
    m9t13_04bbabb_odBoxOk 15
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_22 :
    m9t13_04bbabb_odBoxOk 15
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_23 :
    m9t13_04bbabb_odBoxOk 15
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_24 :
    m9t13_04bbabb_odBoxOk 15
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_25 :
    m9t13_04bbabb_odBoxOk 15
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_26 :
    m9t13_04bbabb_odBoxOk 15
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od15_27 :
    m9t13_04bbabb_odBoxOk 15
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 15
      48 1 16 1 m9t13_04bbabb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od15_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od16_0 :
    m9t13_04bbabb_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_1 :
    m9t13_04bbabb_odBoxOk 16
      ⟨35, 36, 2, 31, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_2 :
    m9t13_04bbabb_odBoxOk 16
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_3 :
    m9t13_04bbabb_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_4 :
    m9t13_04bbabb_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_5 :
    m9t13_04bbabb_odBoxOk 16
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_6 :
    m9t13_04bbabb_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_7 :
    m9t13_04bbabb_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_8 :
    m9t13_04bbabb_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_9 :
    m9t13_04bbabb_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_10 :
    m9t13_04bbabb_odBoxOk 16
      ⟨22, 23, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_11 :
    m9t13_04bbabb_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_12 :
    m9t13_04bbabb_odBoxOk 16
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_13 :
    m9t13_04bbabb_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_14 :
    m9t13_04bbabb_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_15 :
    m9t13_04bbabb_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_16 :
    m9t13_04bbabb_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_17 :
    m9t13_04bbabb_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_18 :
    m9t13_04bbabb_odBoxOk 16
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_19 :
    m9t13_04bbabb_odBoxOk 16
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_20 :
    m9t13_04bbabb_odBoxOk 16
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_21 :
    m9t13_04bbabb_odBoxOk 16
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_22 :
    m9t13_04bbabb_odBoxOk 16
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_23 :
    m9t13_04bbabb_odBoxOk 16
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_24 :
    m9t13_04bbabb_odBoxOk 16
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_25 :
    m9t13_04bbabb_odBoxOk 16
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od16_26 :
    m9t13_04bbabb_odBoxOk 16
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 16
      48 1 17 1 m9t13_04bbabb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od16_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od17_0 :
    m9t13_04bbabb_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_1 :
    m9t13_04bbabb_odBoxOk 17
      ⟨37, 38, 2, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_2 :
    m9t13_04bbabb_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_3 :
    m9t13_04bbabb_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_4 :
    m9t13_04bbabb_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_5 :
    m9t13_04bbabb_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_6 :
    m9t13_04bbabb_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_7 :
    m9t13_04bbabb_odBoxOk 17
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_8 :
    m9t13_04bbabb_odBoxOk 17
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_9 :
    m9t13_04bbabb_odBoxOk 17
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_10 :
    m9t13_04bbabb_odBoxOk 17
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_11 :
    m9t13_04bbabb_odBoxOk 17
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_12 :
    m9t13_04bbabb_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_13 :
    m9t13_04bbabb_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_14 :
    m9t13_04bbabb_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_15 :
    m9t13_04bbabb_odBoxOk 17
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_16 :
    m9t13_04bbabb_odBoxOk 17
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_17 :
    m9t13_04bbabb_odBoxOk 17
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_18 :
    m9t13_04bbabb_odBoxOk 17
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_19 :
    m9t13_04bbabb_odBoxOk 17
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_20 :
    m9t13_04bbabb_odBoxOk 17
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_21 :
    m9t13_04bbabb_odBoxOk 17
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_22 :
    m9t13_04bbabb_odBoxOk 17
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od17_23 :
    m9t13_04bbabb_odBoxOk 17
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 17
      48 1 18 1 m9t13_04bbabb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od17_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od18_0 :
    m9t13_04bbabb_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_1 :
    m9t13_04bbabb_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_2 :
    m9t13_04bbabb_odBoxOk 18
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_3 :
    m9t13_04bbabb_odBoxOk 18
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_4 :
    m9t13_04bbabb_odBoxOk 18
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_5 :
    m9t13_04bbabb_odBoxOk 18
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_6 :
    m9t13_04bbabb_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_7 :
    m9t13_04bbabb_odBoxOk 18
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_8 :
    m9t13_04bbabb_odBoxOk 18
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_9 :
    m9t13_04bbabb_odBoxOk 18
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_10 :
    m9t13_04bbabb_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_11 :
    m9t13_04bbabb_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_12 :
    m9t13_04bbabb_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_13 :
    m9t13_04bbabb_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_14 :
    m9t13_04bbabb_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_15 :
    m9t13_04bbabb_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_16 :
    m9t13_04bbabb_odBoxOk 18
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_17 :
    m9t13_04bbabb_odBoxOk 18
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_18 :
    m9t13_04bbabb_odBoxOk 18
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_19 :
    m9t13_04bbabb_odBoxOk 18
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_20 :
    m9t13_04bbabb_odBoxOk 18
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_21 :
    m9t13_04bbabb_odBoxOk 18
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_22 :
    m9t13_04bbabb_odBoxOk 18
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od18_23 :
    m9t13_04bbabb_odBoxOk 18
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 18
      48 1 19 1 m9t13_04bbabb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od18_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od19_0 :
    m9t13_04bbabb_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_1 :
    m9t13_04bbabb_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_2 :
    m9t13_04bbabb_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_3 :
    m9t13_04bbabb_odBoxOk 19
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_4 :
    m9t13_04bbabb_odBoxOk 19
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_5 :
    m9t13_04bbabb_odBoxOk 19
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_6 :
    m9t13_04bbabb_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_7 :
    m9t13_04bbabb_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_8 :
    m9t13_04bbabb_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_9 :
    m9t13_04bbabb_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_10 :
    m9t13_04bbabb_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_11 :
    m9t13_04bbabb_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_12 :
    m9t13_04bbabb_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_13 :
    m9t13_04bbabb_odBoxOk 19
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_14 :
    m9t13_04bbabb_odBoxOk 19
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_15 :
    m9t13_04bbabb_odBoxOk 19
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_16 :
    m9t13_04bbabb_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_17 :
    m9t13_04bbabb_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_18 :
    m9t13_04bbabb_odBoxOk 19
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_19 :
    m9t13_04bbabb_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od19_20 :
    m9t13_04bbabb_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 19
      48 1 20 1 m9t13_04bbabb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od19_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od20_0 :
    m9t13_04bbabb_odBoxOk 20
      ⟨42, 43, 2, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_1 :
    m9t13_04bbabb_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_2 :
    m9t13_04bbabb_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_3 :
    m9t13_04bbabb_odBoxOk 20
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_4 :
    m9t13_04bbabb_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_5 :
    m9t13_04bbabb_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_6 :
    m9t13_04bbabb_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_7 :
    m9t13_04bbabb_odBoxOk 20
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_8 :
    m9t13_04bbabb_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_9 :
    m9t13_04bbabb_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_10 :
    m9t13_04bbabb_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_11 :
    m9t13_04bbabb_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_12 :
    m9t13_04bbabb_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_13 :
    m9t13_04bbabb_odBoxOk 20
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_14 :
    m9t13_04bbabb_odBoxOk 20
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_15 :
    m9t13_04bbabb_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_16 :
    m9t13_04bbabb_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_17 :
    m9t13_04bbabb_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_18 :
    m9t13_04bbabb_odBoxOk 20
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od20_19 :
    m9t13_04bbabb_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 20
      48 1 21 1 m9t13_04bbabb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od20_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od21_0 :
    m9t13_04bbabb_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_1 :
    m9t13_04bbabb_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_2 :
    m9t13_04bbabb_odBoxOk 21
      ⟨23, 24, 1, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_3 :
    m9t13_04bbabb_odBoxOk 21
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_4 :
    m9t13_04bbabb_odBoxOk 21
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_5 :
    m9t13_04bbabb_odBoxOk 21
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_6 :
    m9t13_04bbabb_odBoxOk 21
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_7 :
    m9t13_04bbabb_odBoxOk 21
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_8 :
    m9t13_04bbabb_odBoxOk 21
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_9 :
    m9t13_04bbabb_odBoxOk 21
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_10 :
    m9t13_04bbabb_odBoxOk 21
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_11 :
    m9t13_04bbabb_odBoxOk 21
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_12 :
    m9t13_04bbabb_odBoxOk 21
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_13 :
    m9t13_04bbabb_odBoxOk 21
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_14 :
    m9t13_04bbabb_odBoxOk 21
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_15 :
    m9t13_04bbabb_odBoxOk 21
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_16 :
    m9t13_04bbabb_odBoxOk 21
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_17 :
    m9t13_04bbabb_odBoxOk 21
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od21_18 :
    m9t13_04bbabb_odBoxOk 21
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 21
      48 1 22 1 m9t13_04bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od21_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od22_0 :
    m9t13_04bbabb_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_1 :
    m9t13_04bbabb_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_2 :
    m9t13_04bbabb_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_3 :
    m9t13_04bbabb_odBoxOk 22
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_4 :
    m9t13_04bbabb_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_5 :
    m9t13_04bbabb_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_6 :
    m9t13_04bbabb_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_7 :
    m9t13_04bbabb_odBoxOk 22
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_8 :
    m9t13_04bbabb_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_9 :
    m9t13_04bbabb_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_10 :
    m9t13_04bbabb_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_11 :
    m9t13_04bbabb_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_12 :
    m9t13_04bbabb_odBoxOk 22
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_13 :
    m9t13_04bbabb_odBoxOk 22
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_14 :
    m9t13_04bbabb_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_15 :
    m9t13_04bbabb_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_16 :
    m9t13_04bbabb_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_17 :
    m9t13_04bbabb_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od22_18 :
    m9t13_04bbabb_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 22
      48 1 23 1 m9t13_04bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od22_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od23_0 :
    m9t13_04bbabb_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_1 :
    m9t13_04bbabb_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_2 :
    m9t13_04bbabb_odBoxOk 23
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_3 :
    m9t13_04bbabb_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_4 :
    m9t13_04bbabb_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_5 :
    m9t13_04bbabb_odBoxOk 23
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_6 :
    m9t13_04bbabb_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_7 :
    m9t13_04bbabb_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_8 :
    m9t13_04bbabb_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_9 :
    m9t13_04bbabb_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_10 :
    m9t13_04bbabb_odBoxOk 23
      ⟨33, 35, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_11 :
    m9t13_04bbabb_odBoxOk 23
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_12 :
    m9t13_04bbabb_odBoxOk 23
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_13 :
    m9t13_04bbabb_odBoxOk 23
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_14 :
    m9t13_04bbabb_odBoxOk 23
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_15 :
    m9t13_04bbabb_odBoxOk 23
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od23_16 :
    m9t13_04bbabb_odBoxOk 23
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 23
      48 1 24 1 m9t13_04bbabb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od23_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od24_0 :
    m9t13_04bbabb_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_1 :
    m9t13_04bbabb_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_2 :
    m9t13_04bbabb_odBoxOk 24
      ⟨26, 27, 1, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_3 :
    m9t13_04bbabb_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_4 :
    m9t13_04bbabb_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_5 :
    m9t13_04bbabb_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_6 :
    m9t13_04bbabb_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_7 :
    m9t13_04bbabb_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_8 :
    m9t13_04bbabb_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_9 :
    m9t13_04bbabb_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_10 :
    m9t13_04bbabb_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_11 :
    m9t13_04bbabb_odBoxOk 24
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_12 :
    m9t13_04bbabb_odBoxOk 24
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_13 :
    m9t13_04bbabb_odBoxOk 24
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_14 :
    m9t13_04bbabb_odBoxOk 24
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_15 :
    m9t13_04bbabb_odBoxOk 24
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od24_16 :
    m9t13_04bbabb_odBoxOk 24
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 24
      48 1 25 1 m9t13_04bbabb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od24_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od25_0 :
    m9t13_04bbabb_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_1 :
    m9t13_04bbabb_odBoxOk 25
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_2 :
    m9t13_04bbabb_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_3 :
    m9t13_04bbabb_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_4 :
    m9t13_04bbabb_odBoxOk 25
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_5 :
    m9t13_04bbabb_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_6 :
    m9t13_04bbabb_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_7 :
    m9t13_04bbabb_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_8 :
    m9t13_04bbabb_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_9 :
    m9t13_04bbabb_odBoxOk 25
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_10 :
    m9t13_04bbabb_odBoxOk 25
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_11 :
    m9t13_04bbabb_odBoxOk 25
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_12 :
    m9t13_04bbabb_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_13 :
    m9t13_04bbabb_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_14 :
    m9t13_04bbabb_odBoxOk 25
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od25_15 :
    m9t13_04bbabb_odBoxOk 25
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 25
      48 1 26 1 m9t13_04bbabb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od25_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od26_0 :
    m9t13_04bbabb_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_1 :
    m9t13_04bbabb_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_2 :
    m9t13_04bbabb_odBoxOk 26
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_3 :
    m9t13_04bbabb_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_4 :
    m9t13_04bbabb_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_5 :
    m9t13_04bbabb_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_6 :
    m9t13_04bbabb_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_7 :
    m9t13_04bbabb_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_8 :
    m9t13_04bbabb_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_9 :
    m9t13_04bbabb_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_10 :
    m9t13_04bbabb_odBoxOk 26
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_11 :
    m9t13_04bbabb_odBoxOk 26
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_12 :
    m9t13_04bbabb_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_13 :
    m9t13_04bbabb_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_14 :
    m9t13_04bbabb_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od26_15 :
    m9t13_04bbabb_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 26
      48 1 27 1 m9t13_04bbabb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od26_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t13_04bbabb_od27_0 :
    m9t13_04bbabb_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_1 :
    m9t13_04bbabb_odBoxOk 27
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_2 :
    m9t13_04bbabb_odBoxOk 27
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_3 :
    m9t13_04bbabb_odBoxOk 27
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_4 :
    m9t13_04bbabb_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_5 :
    m9t13_04bbabb_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_6 :
    m9t13_04bbabb_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_7 :
    m9t13_04bbabb_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_8 :
    m9t13_04bbabb_odBoxOk 27
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_9 :
    m9t13_04bbabb_odBoxOk 27
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_10 :
    m9t13_04bbabb_odBoxOk 27
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_11 :
    m9t13_04bbabb_odBoxOk 27
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_12 :
    m9t13_04bbabb_odBoxOk 27
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od27_13 :
    m9t13_04bbabb_odBoxOk 27
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 27
      48 1 28 1 m9t13_04bbabb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od27_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
