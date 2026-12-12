/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204baCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.51675]x[1.386,1.3865]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m9t02_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04ba_od12_0 :
    m9t02_04ba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_1 :
    m9t02_04ba_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_2 :
    m9t02_04ba_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_3 :
    m9t02_04ba_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_4 :
    m9t02_04ba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_5 :
    m9t02_04ba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_6 :
    m9t02_04ba_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_7 :
    m9t02_04ba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_8 :
    m9t02_04ba_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_9 :
    m9t02_04ba_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_10 :
    m9t02_04ba_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_11 :
    m9t02_04ba_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_12 :
    m9t02_04ba_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_13 :
    m9t02_04ba_odBoxOk 12
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_14 :
    m9t02_04ba_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_15 :
    m9t02_04ba_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_16 :
    m9t02_04ba_odBoxOk 12
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_17 :
    m9t02_04ba_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_18 :
    m9t02_04ba_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_19 :
    m9t02_04ba_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_20 :
    m9t02_04ba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_21 :
    m9t02_04ba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_22 :
    m9t02_04ba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_23 :
    m9t02_04ba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_24 :
    m9t02_04ba_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_25 :
    m9t02_04ba_odBoxOk 12
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_26 :
    m9t02_04ba_odBoxOk 12
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_27 :
    m9t02_04ba_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_28 :
    m9t02_04ba_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_29 :
    m9t02_04ba_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_30 :
    m9t02_04ba_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_31 :
    m9t02_04ba_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_32 :
    m9t02_04ba_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_33 :
    m9t02_04ba_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_34 :
    m9t02_04ba_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_35 :
    m9t02_04ba_odBoxOk 12
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_36 :
    m9t02_04ba_odBoxOk 12
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_37 :
    m9t02_04ba_odBoxOk 12
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_38 :
    m9t02_04ba_odBoxOk 12
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_39 :
    m9t02_04ba_odBoxOk 12
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_40 :
    m9t02_04ba_odBoxOk 12
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_41 :
    m9t02_04ba_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_42 :
    m9t02_04ba_odBoxOk 12
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_43 :
    m9t02_04ba_odBoxOk 12
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od12_44 :
    m9t02_04ba_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04ba_pPos m9t02_04ba_pNeg m9t02_04ba_pPosCol m9t02_04ba_pNegCol
      2066 2067 5544 5546 4000 12
      48 1 13 1 m9t02_04ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od12_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04ba_od13_0 :
    m9t02_04ba_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_1 :
    m9t02_04ba_odBoxOk 13
      ⟨57, 58, 4, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_2 :
    m9t02_04ba_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_3 :
    m9t02_04ba_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_4 :
    m9t02_04ba_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_5 :
    m9t02_04ba_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_6 :
    m9t02_04ba_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_7 :
    m9t02_04ba_odBoxOk 13
      ⟨125, 127, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_8 :
    m9t02_04ba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_9 :
    m9t02_04ba_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_10 :
    m9t02_04ba_odBoxOk 13
      ⟨131, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_11 :
    m9t02_04ba_odBoxOk 13
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_12 :
    m9t02_04ba_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_13 :
    m9t02_04ba_odBoxOk 13
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_14 :
    m9t02_04ba_odBoxOk 13
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_15 :
    m9t02_04ba_odBoxOk 13
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_16 :
    m9t02_04ba_odBoxOk 13
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_17 :
    m9t02_04ba_odBoxOk 13
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_18 :
    m9t02_04ba_odBoxOk 13
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_19 :
    m9t02_04ba_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_20 :
    m9t02_04ba_odBoxOk 13
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_21 :
    m9t02_04ba_odBoxOk 13
      ⟨175, 183, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_22 :
    m9t02_04ba_odBoxOk 13
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_23 :
    m9t02_04ba_odBoxOk 13
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_24 :
    m9t02_04ba_odBoxOk 13
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_25 :
    m9t02_04ba_odBoxOk 13
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_26 :
    m9t02_04ba_odBoxOk 13
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_27 :
    m9t02_04ba_odBoxOk 13
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_28 :
    m9t02_04ba_odBoxOk 13
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_29 :
    m9t02_04ba_odBoxOk 13
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_30 :
    m9t02_04ba_odBoxOk 13
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_31 :
    m9t02_04ba_odBoxOk 13
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_32 :
    m9t02_04ba_odBoxOk 13
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_33 :
    m9t02_04ba_odBoxOk 13
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_34 :
    m9t02_04ba_odBoxOk 13
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_35 :
    m9t02_04ba_odBoxOk 13
      ⟨287, 303, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_36 :
    m9t02_04ba_odBoxOk 13
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_37 :
    m9t02_04ba_odBoxOk 13
      ⟨319, 335, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_38 :
    m9t02_04ba_odBoxOk 13
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_39 :
    m9t02_04ba_odBoxOk 13
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od13_40 :
    m9t02_04ba_odBoxOk 13
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04ba_pPos m9t02_04ba_pNeg m9t02_04ba_pPosCol m9t02_04ba_pNegCol
      2066 2067 5544 5546 4000 13
      48 1 14 1 m9t02_04ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od13_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04ba_od14_0 :
    m9t02_04ba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_1 :
    m9t02_04ba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_2 :
    m9t02_04ba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_3 :
    m9t02_04ba_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_4 :
    m9t02_04ba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_5 :
    m9t02_04ba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_6 :
    m9t02_04ba_odBoxOk 14
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_7 :
    m9t02_04ba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_8 :
    m9t02_04ba_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_9 :
    m9t02_04ba_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_10 :
    m9t02_04ba_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_11 :
    m9t02_04ba_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_12 :
    m9t02_04ba_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_13 :
    m9t02_04ba_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_14 :
    m9t02_04ba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_15 :
    m9t02_04ba_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_16 :
    m9t02_04ba_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_17 :
    m9t02_04ba_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_18 :
    m9t02_04ba_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_19 :
    m9t02_04ba_odBoxOk 14
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_20 :
    m9t02_04ba_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_21 :
    m9t02_04ba_odBoxOk 14
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_22 :
    m9t02_04ba_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_23 :
    m9t02_04ba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_24 :
    m9t02_04ba_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_25 :
    m9t02_04ba_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_26 :
    m9t02_04ba_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_27 :
    m9t02_04ba_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_28 :
    m9t02_04ba_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_29 :
    m9t02_04ba_odBoxOk 14
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_30 :
    m9t02_04ba_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_31 :
    m9t02_04ba_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_32 :
    m9t02_04ba_odBoxOk 14
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_33 :
    m9t02_04ba_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_34 :
    m9t02_04ba_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_35 :
    m9t02_04ba_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_36 :
    m9t02_04ba_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od14_37 :
    m9t02_04ba_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04ba_pPos m9t02_04ba_pNeg m9t02_04ba_pPosCol m9t02_04ba_pNegCol
      2066 2067 5544 5546 4000 14
      48 1 15 1 m9t02_04ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od14_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04ba_od15_0 :
    m9t02_04ba_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_1 :
    m9t02_04ba_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_2 :
    m9t02_04ba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_3 :
    m9t02_04ba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_4 :
    m9t02_04ba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_5 :
    m9t02_04ba_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_6 :
    m9t02_04ba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_7 :
    m9t02_04ba_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_8 :
    m9t02_04ba_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_9 :
    m9t02_04ba_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_10 :
    m9t02_04ba_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_11 :
    m9t02_04ba_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_12 :
    m9t02_04ba_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_13 :
    m9t02_04ba_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_14 :
    m9t02_04ba_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_15 :
    m9t02_04ba_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_16 :
    m9t02_04ba_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_17 :
    m9t02_04ba_odBoxOk 15
      ⟨91, 95, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_18 :
    m9t02_04ba_odBoxOk 15
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_19 :
    m9t02_04ba_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_20 :
    m9t02_04ba_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_21 :
    m9t02_04ba_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_22 :
    m9t02_04ba_odBoxOk 15
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_23 :
    m9t02_04ba_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_24 :
    m9t02_04ba_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_25 :
    m9t02_04ba_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_26 :
    m9t02_04ba_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_27 :
    m9t02_04ba_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_28 :
    m9t02_04ba_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_29 :
    m9t02_04ba_odBoxOk 15
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_30 :
    m9t02_04ba_odBoxOk 15
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_31 :
    m9t02_04ba_odBoxOk 15
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_32 :
    m9t02_04ba_odBoxOk 15
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_33 :
    m9t02_04ba_odBoxOk 15
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_34 :
    m9t02_04ba_odBoxOk 15
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_35 :
    m9t02_04ba_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04ba_od15_36 :
    m9t02_04ba_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04ba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04ba_pPos m9t02_04ba_pNeg m9t02_04ba_pPosCol m9t02_04ba_pNegCol
      2066 2067 5544 5546 4000 15
      48 1 16 1 m9t02_04ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04ba_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
