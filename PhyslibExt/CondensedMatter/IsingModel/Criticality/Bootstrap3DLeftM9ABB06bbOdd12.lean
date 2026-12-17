/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 12 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..23]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od16_0 :
    m9abb_06bb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_1 :
    m9abb_06bb_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_2 :
    m9abb_06bb_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_3 :
    m9abb_06bb_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_4 :
    m9abb_06bb_odBoxOk 16
      ⟨36, 37, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_5 :
    m9abb_06bb_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_6 :
    m9abb_06bb_odBoxOk 16
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_7 :
    m9abb_06bb_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_8 :
    m9abb_06bb_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_9 :
    m9abb_06bb_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_10 :
    m9abb_06bb_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_11 :
    m9abb_06bb_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_12 :
    m9abb_06bb_odBoxOk 16
      ⟨22, 23, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_13 :
    m9abb_06bb_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_14 :
    m9abb_06bb_odBoxOk 16
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_15 :
    m9abb_06bb_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_16 :
    m9abb_06bb_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_17 :
    m9abb_06bb_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_18 :
    m9abb_06bb_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_19 :
    m9abb_06bb_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_20 :
    m9abb_06bb_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_21 :
    m9abb_06bb_odBoxOk 16
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_22 :
    m9abb_06bb_odBoxOk 16
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_23 :
    m9abb_06bb_odBoxOk 16
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_24 :
    m9abb_06bb_odBoxOk 16
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_25 :
    m9abb_06bb_odBoxOk 16
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_26 :
    m9abb_06bb_odBoxOk 16
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_27 :
    m9abb_06bb_odBoxOk 16
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_28 :
    m9abb_06bb_odBoxOk 16
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od16_29 :
    m9abb_06bb_odBoxOk 16
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 16
      48 1 17 1 m9abb_06bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od16_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od17_0 :
    m9abb_06bb_odBoxOk 17
      ⟨72, 73, 4, 30, 11, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_1 :
    m9abb_06bb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_2 :
    m9abb_06bb_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_3 :
    m9abb_06bb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_4 :
    m9abb_06bb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_5 :
    m9abb_06bb_odBoxOk 17
      ⟨77, 78, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_6 :
    m9abb_06bb_odBoxOk 17
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_7 :
    m9abb_06bb_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_8 :
    m9abb_06bb_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_9 :
    m9abb_06bb_odBoxOk 17
      ⟨83, 85, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_10 :
    m9abb_06bb_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_11 :
    m9abb_06bb_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_12 :
    m9abb_06bb_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_13 :
    m9abb_06bb_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_14 :
    m9abb_06bb_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_15 :
    m9abb_06bb_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_16 :
    m9abb_06bb_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_17 :
    m9abb_06bb_odBoxOk 17
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_18 :
    m9abb_06bb_odBoxOk 17
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_19 :
    m9abb_06bb_odBoxOk 17
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_20 :
    m9abb_06bb_odBoxOk 17
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_21 :
    m9abb_06bb_odBoxOk 17
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_22 :
    m9abb_06bb_odBoxOk 17
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_23 :
    m9abb_06bb_odBoxOk 17
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_24 :
    m9abb_06bb_odBoxOk 17
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_25 :
    m9abb_06bb_odBoxOk 17
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_26 :
    m9abb_06bb_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_27 :
    m9abb_06bb_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_28 :
    m9abb_06bb_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_29 :
    m9abb_06bb_odBoxOk 17
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_30 :
    m9abb_06bb_odBoxOk 17
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_31 :
    m9abb_06bb_odBoxOk 17
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_32 :
    m9abb_06bb_odBoxOk 17
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_33 :
    m9abb_06bb_odBoxOk 17
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_34 :
    m9abb_06bb_odBoxOk 17
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_35 :
    m9abb_06bb_odBoxOk 17
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_36 :
    m9abb_06bb_odBoxOk 17
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_37 :
    m9abb_06bb_odBoxOk 17
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_38 :
    m9abb_06bb_odBoxOk 17
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od17_39 :
    m9abb_06bb_odBoxOk 17
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 17
      48 1 18 1 m9abb_06bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od17_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od18_0 :
    m9abb_06bb_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_1 :
    m9abb_06bb_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_2 :
    m9abb_06bb_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_3 :
    m9abb_06bb_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_4 :
    m9abb_06bb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_5 :
    m9abb_06bb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_6 :
    m9abb_06bb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_7 :
    m9abb_06bb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_8 :
    m9abb_06bb_odBoxOk 18
      ⟨91, 95, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_9 :
    m9abb_06bb_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_10 :
    m9abb_06bb_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_11 :
    m9abb_06bb_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_12 :
    m9abb_06bb_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_13 :
    m9abb_06bb_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_14 :
    m9abb_06bb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_15 :
    m9abb_06bb_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_16 :
    m9abb_06bb_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_17 :
    m9abb_06bb_odBoxOk 18
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_18 :
    m9abb_06bb_odBoxOk 18
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_19 :
    m9abb_06bb_odBoxOk 18
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_20 :
    m9abb_06bb_odBoxOk 18
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_21 :
    m9abb_06bb_odBoxOk 18
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_22 :
    m9abb_06bb_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_23 :
    m9abb_06bb_odBoxOk 18
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_24 :
    m9abb_06bb_odBoxOk 18
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od18_25 :
    m9abb_06bb_odBoxOk 18
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 18
      48 1 19 1 m9abb_06bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od18_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od19_0 :
    m9abb_06bb_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_1 :
    m9abb_06bb_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_2 :
    m9abb_06bb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_3 :
    m9abb_06bb_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_4 :
    m9abb_06bb_odBoxOk 19
      ⟨42, 43, 2, 27, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_5 :
    m9abb_06bb_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_6 :
    m9abb_06bb_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_7 :
    m9abb_06bb_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_8 :
    m9abb_06bb_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_9 :
    m9abb_06bb_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_10 :
    m9abb_06bb_odBoxOk 19
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_11 :
    m9abb_06bb_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_12 :
    m9abb_06bb_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_13 :
    m9abb_06bb_odBoxOk 19
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_14 :
    m9abb_06bb_odBoxOk 19
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_15 :
    m9abb_06bb_odBoxOk 19
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_16 :
    m9abb_06bb_odBoxOk 19
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_17 :
    m9abb_06bb_odBoxOk 19
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_18 :
    m9abb_06bb_odBoxOk 19
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_19 :
    m9abb_06bb_odBoxOk 19
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_20 :
    m9abb_06bb_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_21 :
    m9abb_06bb_odBoxOk 19
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_22 :
    m9abb_06bb_odBoxOk 19
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_23 :
    m9abb_06bb_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_24 :
    m9abb_06bb_odBoxOk 19
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_25 :
    m9abb_06bb_odBoxOk 19
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_26 :
    m9abb_06bb_odBoxOk 19
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_27 :
    m9abb_06bb_odBoxOk 19
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_28 :
    m9abb_06bb_odBoxOk 19
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_29 :
    m9abb_06bb_odBoxOk 19
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_30 :
    m9abb_06bb_odBoxOk 19
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_31 :
    m9abb_06bb_odBoxOk 19
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_32 :
    m9abb_06bb_odBoxOk 19
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_33 :
    m9abb_06bb_odBoxOk 19
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_34 :
    m9abb_06bb_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od19_35 :
    m9abb_06bb_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 19
      48 1 20 1 m9abb_06bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od19_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od20_0 :
    m9abb_06bb_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_1 :
    m9abb_06bb_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_2 :
    m9abb_06bb_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_3 :
    m9abb_06bb_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_4 :
    m9abb_06bb_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_5 :
    m9abb_06bb_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_6 :
    m9abb_06bb_odBoxOk 20
      ⟨95, 99, 4, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_7 :
    m9abb_06bb_odBoxOk 20
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_8 :
    m9abb_06bb_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_9 :
    m9abb_06bb_odBoxOk 20
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_10 :
    m9abb_06bb_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_11 :
    m9abb_06bb_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_12 :
    m9abb_06bb_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_13 :
    m9abb_06bb_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_14 :
    m9abb_06bb_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_15 :
    m9abb_06bb_odBoxOk 20
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_16 :
    m9abb_06bb_odBoxOk 20
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_17 :
    m9abb_06bb_odBoxOk 20
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_18 :
    m9abb_06bb_odBoxOk 20
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_19 :
    m9abb_06bb_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_20 :
    m9abb_06bb_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_21 :
    m9abb_06bb_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od20_22 :
    m9abb_06bb_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 20
      48 1 21 1 m9abb_06bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od20_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od21_0 :
    m9abb_06bb_odBoxOk 21
      ⟨44, 45, 2, 26, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_1 :
    m9abb_06bb_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_2 :
    m9abb_06bb_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_3 :
    m9abb_06bb_odBoxOk 21
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_4 :
    m9abb_06bb_odBoxOk 21
      ⟨47, 48, 2, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_5 :
    m9abb_06bb_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_6 :
    m9abb_06bb_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_7 :
    m9abb_06bb_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_8 :
    m9abb_06bb_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_9 :
    m9abb_06bb_odBoxOk 21
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_10 :
    m9abb_06bb_odBoxOk 21
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_11 :
    m9abb_06bb_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_12 :
    m9abb_06bb_odBoxOk 21
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_13 :
    m9abb_06bb_odBoxOk 21
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_14 :
    m9abb_06bb_odBoxOk 21
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_15 :
    m9abb_06bb_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_16 :
    m9abb_06bb_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_17 :
    m9abb_06bb_odBoxOk 21
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_18 :
    m9abb_06bb_odBoxOk 21
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_19 :
    m9abb_06bb_odBoxOk 21
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_20 :
    m9abb_06bb_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_21 :
    m9abb_06bb_odBoxOk 21
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_22 :
    m9abb_06bb_odBoxOk 21
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_23 :
    m9abb_06bb_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_24 :
    m9abb_06bb_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_25 :
    m9abb_06bb_odBoxOk 21
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_26 :
    m9abb_06bb_odBoxOk 21
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_27 :
    m9abb_06bb_odBoxOk 21
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_28 :
    m9abb_06bb_odBoxOk 21
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_29 :
    m9abb_06bb_odBoxOk 21
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_30 :
    m9abb_06bb_odBoxOk 21
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_31 :
    m9abb_06bb_odBoxOk 21
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_32 :
    m9abb_06bb_odBoxOk 21
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od21_33 :
    m9abb_06bb_odBoxOk 21
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 21
      48 1 22 1 m9abb_06bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od21_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od22_0 :
    m9abb_06bb_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_1 :
    m9abb_06bb_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_2 :
    m9abb_06bb_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_3 :
    m9abb_06bb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_4 :
    m9abb_06bb_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_5 :
    m9abb_06bb_odBoxOk 22
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_6 :
    m9abb_06bb_odBoxOk 22
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_7 :
    m9abb_06bb_odBoxOk 22
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_8 :
    m9abb_06bb_odBoxOk 22
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_9 :
    m9abb_06bb_odBoxOk 22
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_10 :
    m9abb_06bb_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_11 :
    m9abb_06bb_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_12 :
    m9abb_06bb_odBoxOk 22
      ⟨129, 137, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_13 :
    m9abb_06bb_odBoxOk 22
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_14 :
    m9abb_06bb_odBoxOk 22
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_15 :
    m9abb_06bb_odBoxOk 22
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_16 :
    m9abb_06bb_odBoxOk 22
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_17 :
    m9abb_06bb_odBoxOk 22
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_18 :
    m9abb_06bb_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od22_19 :
    m9abb_06bb_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 22
      48 1 23 1 m9abb_06bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od22_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9abb_06bb_od23_0 :
    m9abb_06bb_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_1 :
    m9abb_06bb_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_2 :
    m9abb_06bb_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_3 :
    m9abb_06bb_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_4 :
    m9abb_06bb_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_5 :
    m9abb_06bb_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_6 :
    m9abb_06bb_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_7 :
    m9abb_06bb_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_8 :
    m9abb_06bb_odBoxOk 23
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_9 :
    m9abb_06bb_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_10 :
    m9abb_06bb_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_11 :
    m9abb_06bb_odBoxOk 23
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_12 :
    m9abb_06bb_odBoxOk 23
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_13 :
    m9abb_06bb_odBoxOk 23
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_14 :
    m9abb_06bb_odBoxOk 23
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_15 :
    m9abb_06bb_odBoxOk 23
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_16 :
    m9abb_06bb_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_17 :
    m9abb_06bb_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_18 :
    m9abb_06bb_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_19 :
    m9abb_06bb_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_20 :
    m9abb_06bb_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_21 :
    m9abb_06bb_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_22 :
    m9abb_06bb_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_23 :
    m9abb_06bb_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_24 :
    m9abb_06bb_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_25 :
    m9abb_06bb_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_26 :
    m9abb_06bb_odBoxOk 23
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_27 :
    m9abb_06bb_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_28 :
    m9abb_06bb_odBoxOk 23
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od23_29 :
    m9abb_06bb_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 23
      48 1 24 1 m9abb_06bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od23_29 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
