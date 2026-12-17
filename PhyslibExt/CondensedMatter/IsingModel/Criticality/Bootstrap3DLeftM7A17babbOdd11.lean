/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babbCore

/-!
# Mixed Odd Chunk 11 for `[0.512375,0.51275]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..21]` for `m7a_17babb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babb_od13_0 :
    m7a_17babb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_1 :
    m7a_17babb_odBoxOk 13
      ⟨57, 58, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_2 :
    m7a_17babb_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_3 :
    m7a_17babb_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_4 :
    m7a_17babb_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_5 :
    m7a_17babb_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_6 :
    m7a_17babb_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_7 :
    m7a_17babb_odBoxOk 13
      ⟨63, 65, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_8 :
    m7a_17babb_odBoxOk 13
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_9 :
    m7a_17babb_odBoxOk 13
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_10 :
    m7a_17babb_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_11 :
    m7a_17babb_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_12 :
    m7a_17babb_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_13 :
    m7a_17babb_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_14 :
    m7a_17babb_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_15 :
    m7a_17babb_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_16 :
    m7a_17babb_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_17 :
    m7a_17babb_odBoxOk 13
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_18 :
    m7a_17babb_odBoxOk 13
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_19 :
    m7a_17babb_odBoxOk 13
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_20 :
    m7a_17babb_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_21 :
    m7a_17babb_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_22 :
    m7a_17babb_odBoxOk 13
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_23 :
    m7a_17babb_odBoxOk 13
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_24 :
    m7a_17babb_odBoxOk 13
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_25 :
    m7a_17babb_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_26 :
    m7a_17babb_odBoxOk 13
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_27 :
    m7a_17babb_odBoxOk 13
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_28 :
    m7a_17babb_odBoxOk 13
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_29 :
    m7a_17babb_odBoxOk 13
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_30 :
    m7a_17babb_odBoxOk 13
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_31 :
    m7a_17babb_odBoxOk 13
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_32 :
    m7a_17babb_odBoxOk 13
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_33 :
    m7a_17babb_odBoxOk 13
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_34 :
    m7a_17babb_odBoxOk 13
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_35 :
    m7a_17babb_odBoxOk 13
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od13_36 :
    m7a_17babb_odBoxOk 13
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 13
      48 1 14 1 m7a_17babb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od13_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od14_0 :
    m7a_17babb_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_1 :
    m7a_17babb_odBoxOk 14
      ⟨61, 62, 4, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_2 :
    m7a_17babb_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_3 :
    m7a_17babb_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_4 :
    m7a_17babb_odBoxOk 14
      ⟨32, 33, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_5 :
    m7a_17babb_odBoxOk 14
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_6 :
    m7a_17babb_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_7 :
    m7a_17babb_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_8 :
    m7a_17babb_odBoxOk 14
      ⟨36, 37, 2, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_9 :
    m7a_17babb_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_10 :
    m7a_17babb_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_11 :
    m7a_17babb_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_12 :
    m7a_17babb_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_13 :
    m7a_17babb_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_14 :
    m7a_17babb_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_15 :
    m7a_17babb_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_16 :
    m7a_17babb_odBoxOk 14
      ⟨22, 23, 1, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_17 :
    m7a_17babb_odBoxOk 14
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_18 :
    m7a_17babb_odBoxOk 14
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_19 :
    m7a_17babb_odBoxOk 14
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_20 :
    m7a_17babb_odBoxOk 14
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_21 :
    m7a_17babb_odBoxOk 14
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_22 :
    m7a_17babb_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_23 :
    m7a_17babb_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_24 :
    m7a_17babb_odBoxOk 14
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_25 :
    m7a_17babb_odBoxOk 14
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_26 :
    m7a_17babb_odBoxOk 14
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_27 :
    m7a_17babb_odBoxOk 14
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_28 :
    m7a_17babb_odBoxOk 14
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_29 :
    m7a_17babb_odBoxOk 14
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_30 :
    m7a_17babb_odBoxOk 14
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_31 :
    m7a_17babb_odBoxOk 14
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_32 :
    m7a_17babb_odBoxOk 14
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od14_33 :
    m7a_17babb_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 14
      48 1 15 1 m7a_17babb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od14_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od15_0 :
    m7a_17babb_odBoxOk 15
      ⟨32, 33, 2, 32, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_1 :
    m7a_17babb_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_2 :
    m7a_17babb_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_3 :
    m7a_17babb_odBoxOk 15
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_4 :
    m7a_17babb_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_5 :
    m7a_17babb_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_6 :
    m7a_17babb_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_7 :
    m7a_17babb_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_8 :
    m7a_17babb_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_9 :
    m7a_17babb_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_10 :
    m7a_17babb_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_11 :
    m7a_17babb_odBoxOk 15
      ⟨85, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_12 :
    m7a_17babb_odBoxOk 15
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_13 :
    m7a_17babb_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_14 :
    m7a_17babb_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_15 :
    m7a_17babb_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_16 :
    m7a_17babb_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_17 :
    m7a_17babb_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_18 :
    m7a_17babb_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_19 :
    m7a_17babb_odBoxOk 15
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_20 :
    m7a_17babb_odBoxOk 15
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_21 :
    m7a_17babb_odBoxOk 15
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_22 :
    m7a_17babb_odBoxOk 15
      ⟨129, 137, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_23 :
    m7a_17babb_odBoxOk 15
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_24 :
    m7a_17babb_odBoxOk 15
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_25 :
    m7a_17babb_odBoxOk 15
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_26 :
    m7a_17babb_odBoxOk 15
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_27 :
    m7a_17babb_odBoxOk 15
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_28 :
    m7a_17babb_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od15_29 :
    m7a_17babb_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 15
      48 1 16 1 m7a_17babb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od15_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od16_0 :
    m7a_17babb_odBoxOk 16
      ⟨34, 35, 2, 31, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_1 :
    m7a_17babb_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_2 :
    m7a_17babb_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_3 :
    m7a_17babb_odBoxOk 16
      ⟨73, 75, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_4 :
    m7a_17babb_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_5 :
    m7a_17babb_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_6 :
    m7a_17babb_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_7 :
    m7a_17babb_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_8 :
    m7a_17babb_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_9 :
    m7a_17babb_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_10 :
    m7a_17babb_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_11 :
    m7a_17babb_odBoxOk 16
      ⟨89, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_12 :
    m7a_17babb_odBoxOk 16
      ⟨93, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_13 :
    m7a_17babb_odBoxOk 16
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_14 :
    m7a_17babb_odBoxOk 16
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_15 :
    m7a_17babb_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_16 :
    m7a_17babb_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_17 :
    m7a_17babb_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_18 :
    m7a_17babb_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_19 :
    m7a_17babb_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_20 :
    m7a_17babb_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_21 :
    m7a_17babb_odBoxOk 16
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_22 :
    m7a_17babb_odBoxOk 16
      ⟨133, 141, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_23 :
    m7a_17babb_odBoxOk 16
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_24 :
    m7a_17babb_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_25 :
    m7a_17babb_odBoxOk 16
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_26 :
    m7a_17babb_odBoxOk 16
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_27 :
    m7a_17babb_odBoxOk 16
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od16_28 :
    m7a_17babb_odBoxOk 16
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 16
      48 1 17 1 m7a_17babb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od16_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od17_0 :
    m7a_17babb_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_1 :
    m7a_17babb_odBoxOk 17
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_2 :
    m7a_17babb_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_3 :
    m7a_17babb_odBoxOk 17
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_4 :
    m7a_17babb_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_5 :
    m7a_17babb_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_6 :
    m7a_17babb_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_7 :
    m7a_17babb_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_8 :
    m7a_17babb_odBoxOk 17
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_9 :
    m7a_17babb_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_10 :
    m7a_17babb_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_11 :
    m7a_17babb_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_12 :
    m7a_17babb_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_13 :
    m7a_17babb_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_14 :
    m7a_17babb_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_15 :
    m7a_17babb_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_16 :
    m7a_17babb_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_17 :
    m7a_17babb_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_18 :
    m7a_17babb_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_19 :
    m7a_17babb_odBoxOk 17
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_20 :
    m7a_17babb_odBoxOk 17
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_21 :
    m7a_17babb_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_22 :
    m7a_17babb_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_23 :
    m7a_17babb_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_24 :
    m7a_17babb_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od17_25 :
    m7a_17babb_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 17
      48 1 18 1 m7a_17babb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od17_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od18_0 :
    m7a_17babb_odBoxOk 18
      ⟨38, 39, 2, 29, 13, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_1 :
    m7a_17babb_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_2 :
    m7a_17babb_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_3 :
    m7a_17babb_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_4 :
    m7a_17babb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_5 :
    m7a_17babb_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_6 :
    m7a_17babb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_7 :
    m7a_17babb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_8 :
    m7a_17babb_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_9 :
    m7a_17babb_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_10 :
    m7a_17babb_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_11 :
    m7a_17babb_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_12 :
    m7a_17babb_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_13 :
    m7a_17babb_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_14 :
    m7a_17babb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_15 :
    m7a_17babb_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_16 :
    m7a_17babb_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_17 :
    m7a_17babb_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_18 :
    m7a_17babb_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_19 :
    m7a_17babb_odBoxOk 18
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_20 :
    m7a_17babb_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_21 :
    m7a_17babb_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_22 :
    m7a_17babb_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_23 :
    m7a_17babb_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_24 :
    m7a_17babb_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od18_25 :
    m7a_17babb_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 18
      48 1 19 1 m7a_17babb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od18_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od19_0 :
    m7a_17babb_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_1 :
    m7a_17babb_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_2 :
    m7a_17babb_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_3 :
    m7a_17babb_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_4 :
    m7a_17babb_odBoxOk 19
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_5 :
    m7a_17babb_odBoxOk 19
      ⟨45, 47, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_6 :
    m7a_17babb_odBoxOk 19
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_7 :
    m7a_17babb_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_8 :
    m7a_17babb_odBoxOk 19
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_9 :
    m7a_17babb_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_10 :
    m7a_17babb_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_11 :
    m7a_17babb_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_12 :
    m7a_17babb_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_13 :
    m7a_17babb_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_14 :
    m7a_17babb_odBoxOk 19
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_15 :
    m7a_17babb_odBoxOk 19
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_16 :
    m7a_17babb_odBoxOk 19
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_17 :
    m7a_17babb_odBoxOk 19
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_18 :
    m7a_17babb_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_19 :
    m7a_17babb_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_20 :
    m7a_17babb_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_21 :
    m7a_17babb_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od19_22 :
    m7a_17babb_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 19
      48 1 20 1 m7a_17babb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od19_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od20_0 :
    m7a_17babb_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_1 :
    m7a_17babb_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_2 :
    m7a_17babb_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_3 :
    m7a_17babb_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_4 :
    m7a_17babb_odBoxOk 20
      ⟨23, 24, 1, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_5 :
    m7a_17babb_odBoxOk 20
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_6 :
    m7a_17babb_odBoxOk 20
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_7 :
    m7a_17babb_odBoxOk 20
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_8 :
    m7a_17babb_odBoxOk 20
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_9 :
    m7a_17babb_odBoxOk 20
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_10 :
    m7a_17babb_odBoxOk 20
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_11 :
    m7a_17babb_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_12 :
    m7a_17babb_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_13 :
    m7a_17babb_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_14 :
    m7a_17babb_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_15 :
    m7a_17babb_odBoxOk 20
      ⟨34, 36, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_16 :
    m7a_17babb_odBoxOk 20
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_17 :
    m7a_17babb_odBoxOk 20
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_18 :
    m7a_17babb_odBoxOk 20
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_19 :
    m7a_17babb_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_20 :
    m7a_17babb_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od20_21 :
    m7a_17babb_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 20
      48 1 21 1 m7a_17babb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od20_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7a_17babb_od21_0 :
    m7a_17babb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_1 :
    m7a_17babb_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_2 :
    m7a_17babb_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_3 :
    m7a_17babb_odBoxOk 21
      ⟨47, 49, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_4 :
    m7a_17babb_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_5 :
    m7a_17babb_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_6 :
    m7a_17babb_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_7 :
    m7a_17babb_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_8 :
    m7a_17babb_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_9 :
    m7a_17babb_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_10 :
    m7a_17babb_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_11 :
    m7a_17babb_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_12 :
    m7a_17babb_odBoxOk 21
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_13 :
    m7a_17babb_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_14 :
    m7a_17babb_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_15 :
    m7a_17babb_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_16 :
    m7a_17babb_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_17 :
    m7a_17babb_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_18 :
    m7a_17babb_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babb_od21_19 :
    m7a_17babb_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babb_pPos m7a_17babb_pNeg m7a_17babb_pPosCol m7a_17babb_pNegCol
      4099 4102 10310 10320 8000 21
      48 1 22 1 m7a_17babb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babb_od21_19 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
