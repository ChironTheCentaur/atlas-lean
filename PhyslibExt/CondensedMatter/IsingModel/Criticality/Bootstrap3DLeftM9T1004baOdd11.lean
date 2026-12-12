/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004baCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.51675]x[1.402,1.4025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..24]` for `m9t10_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04ba_od14_0 :
    m9t10_04ba_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_1 :
    m9t10_04ba_odBoxOk 14
      ⟨61, 63, 4, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_2 :
    m9t10_04ba_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_3 :
    m9t10_04ba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_4 :
    m9t10_04ba_odBoxOk 14
      ⟨65, 67, 4, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_5 :
    m9t10_04ba_odBoxOk 14
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_6 :
    m9t10_04ba_odBoxOk 14
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_7 :
    m9t10_04ba_odBoxOk 14
      ⟨71, 73, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_8 :
    m9t10_04ba_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_9 :
    m9t10_04ba_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_10 :
    m9t10_04ba_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_11 :
    m9t10_04ba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_12 :
    m9t10_04ba_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_13 :
    m9t10_04ba_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_14 :
    m9t10_04ba_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_15 :
    m9t10_04ba_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_16 :
    m9t10_04ba_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_17 :
    m9t10_04ba_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_18 :
    m9t10_04ba_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_19 :
    m9t10_04ba_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_20 :
    m9t10_04ba_odBoxOk 14
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_21 :
    m9t10_04ba_odBoxOk 14
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_22 :
    m9t10_04ba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_23 :
    m9t10_04ba_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_24 :
    m9t10_04ba_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_25 :
    m9t10_04ba_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_26 :
    m9t10_04ba_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_27 :
    m9t10_04ba_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_28 :
    m9t10_04ba_odBoxOk 14
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_29 :
    m9t10_04ba_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_30 :
    m9t10_04ba_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_31 :
    m9t10_04ba_odBoxOk 14
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_32 :
    m9t10_04ba_odBoxOk 14
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_33 :
    m9t10_04ba_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_34 :
    m9t10_04ba_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_35 :
    m9t10_04ba_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_36 :
    m9t10_04ba_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_37 :
    m9t10_04ba_odBoxOk 14
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od14_38 :
    m9t10_04ba_odBoxOk 14
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 14
      48 1 15 1 m9t10_04ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od14_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od15_0 :
    m9t10_04ba_odBoxOk 15
      ⟨32, 33, 2, 32, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_1 :
    m9t10_04ba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_2 :
    m9t10_04ba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_3 :
    m9t10_04ba_odBoxOk 15
      ⟨34, 35, 2, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_4 :
    m9t10_04ba_odBoxOk 15
      ⟨35, 36, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_5 :
    m9t10_04ba_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_6 :
    m9t10_04ba_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_7 :
    m9t10_04ba_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_8 :
    m9t10_04ba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_9 :
    m9t10_04ba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_10 :
    m9t10_04ba_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_11 :
    m9t10_04ba_odBoxOk 15
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_12 :
    m9t10_04ba_odBoxOk 15
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_13 :
    m9t10_04ba_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_14 :
    m9t10_04ba_odBoxOk 15
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_15 :
    m9t10_04ba_odBoxOk 15
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_16 :
    m9t10_04ba_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_17 :
    m9t10_04ba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_18 :
    m9t10_04ba_odBoxOk 15
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_19 :
    m9t10_04ba_odBoxOk 15
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_20 :
    m9t10_04ba_odBoxOk 15
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_21 :
    m9t10_04ba_odBoxOk 15
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_22 :
    m9t10_04ba_odBoxOk 15
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_23 :
    m9t10_04ba_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_24 :
    m9t10_04ba_odBoxOk 15
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_25 :
    m9t10_04ba_odBoxOk 15
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od15_26 :
    m9t10_04ba_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 15
      48 1 16 1 m9t10_04ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od15_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od16_0 :
    m9t10_04ba_odBoxOk 16
      ⟨34, 35, 2, 31, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_1 :
    m9t10_04ba_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_2 :
    m9t10_04ba_odBoxOk 16
      ⟨71, 73, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_3 :
    m9t10_04ba_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_4 :
    m9t10_04ba_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_5 :
    m9t10_04ba_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_6 :
    m9t10_04ba_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_7 :
    m9t10_04ba_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_8 :
    m9t10_04ba_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_9 :
    m9t10_04ba_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_10 :
    m9t10_04ba_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_11 :
    m9t10_04ba_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_12 :
    m9t10_04ba_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_13 :
    m9t10_04ba_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_14 :
    m9t10_04ba_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_15 :
    m9t10_04ba_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_16 :
    m9t10_04ba_odBoxOk 16
      ⟨99, 103, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_17 :
    m9t10_04ba_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_18 :
    m9t10_04ba_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_19 :
    m9t10_04ba_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_20 :
    m9t10_04ba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_21 :
    m9t10_04ba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_22 :
    m9t10_04ba_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_23 :
    m9t10_04ba_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_24 :
    m9t10_04ba_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_25 :
    m9t10_04ba_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_26 :
    m9t10_04ba_odBoxOk 16
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_27 :
    m9t10_04ba_odBoxOk 16
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_28 :
    m9t10_04ba_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_29 :
    m9t10_04ba_odBoxOk 16
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_30 :
    m9t10_04ba_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_31 :
    m9t10_04ba_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_32 :
    m9t10_04ba_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od16_33 :
    m9t10_04ba_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 16
      48 1 17 1 m9t10_04ba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od16_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od17_0 :
    m9t10_04ba_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_1 :
    m9t10_04ba_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_2 :
    m9t10_04ba_odBoxOk 17
      ⟨75, 77, 4, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_3 :
    m9t10_04ba_odBoxOk 17
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_4 :
    m9t10_04ba_odBoxOk 17
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_5 :
    m9t10_04ba_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_6 :
    m9t10_04ba_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_7 :
    m9t10_04ba_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_8 :
    m9t10_04ba_odBoxOk 17
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_9 :
    m9t10_04ba_odBoxOk 17
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_10 :
    m9t10_04ba_odBoxOk 17
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_11 :
    m9t10_04ba_odBoxOk 17
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_12 :
    m9t10_04ba_odBoxOk 17
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_13 :
    m9t10_04ba_odBoxOk 17
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_14 :
    m9t10_04ba_odBoxOk 17
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_15 :
    m9t10_04ba_odBoxOk 17
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_16 :
    m9t10_04ba_odBoxOk 17
      ⟨117, 125, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_17 :
    m9t10_04ba_odBoxOk 17
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_18 :
    m9t10_04ba_odBoxOk 17
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_19 :
    m9t10_04ba_odBoxOk 17
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_20 :
    m9t10_04ba_odBoxOk 17
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_21 :
    m9t10_04ba_odBoxOk 17
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_22 :
    m9t10_04ba_odBoxOk 17
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_23 :
    m9t10_04ba_odBoxOk 17
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od17_24 :
    m9t10_04ba_odBoxOk 17
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 17
      48 1 18 1 m9t10_04ba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od17_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od18_0 :
    m9t10_04ba_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_1 :
    m9t10_04ba_odBoxOk 18
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_2 :
    m9t10_04ba_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_3 :
    m9t10_04ba_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_4 :
    m9t10_04ba_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_5 :
    m9t10_04ba_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_6 :
    m9t10_04ba_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_7 :
    m9t10_04ba_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_8 :
    m9t10_04ba_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_9 :
    m9t10_04ba_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_10 :
    m9t10_04ba_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_11 :
    m9t10_04ba_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_12 :
    m9t10_04ba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_13 :
    m9t10_04ba_odBoxOk 18
      ⟨51, 53, 2, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_14 :
    m9t10_04ba_odBoxOk 18
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_15 :
    m9t10_04ba_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_16 :
    m9t10_04ba_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_17 :
    m9t10_04ba_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_18 :
    m9t10_04ba_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_19 :
    m9t10_04ba_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_20 :
    m9t10_04ba_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_21 :
    m9t10_04ba_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_22 :
    m9t10_04ba_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_23 :
    m9t10_04ba_odBoxOk 18
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_24 :
    m9t10_04ba_odBoxOk 18
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_25 :
    m9t10_04ba_odBoxOk 18
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_26 :
    m9t10_04ba_odBoxOk 18
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_27 :
    m9t10_04ba_odBoxOk 18
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_28 :
    m9t10_04ba_odBoxOk 18
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_29 :
    m9t10_04ba_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od18_30 :
    m9t10_04ba_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 18
      48 1 19 1 m9t10_04ba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od18_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od19_0 :
    m9t10_04ba_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_1 :
    m9t10_04ba_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_2 :
    m9t10_04ba_odBoxOk 19
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_3 :
    m9t10_04ba_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_4 :
    m9t10_04ba_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_5 :
    m9t10_04ba_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_6 :
    m9t10_04ba_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_7 :
    m9t10_04ba_odBoxOk 19
      ⟨93, 97, 4, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_8 :
    m9t10_04ba_odBoxOk 19
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_9 :
    m9t10_04ba_odBoxOk 19
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_10 :
    m9t10_04ba_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_11 :
    m9t10_04ba_odBoxOk 19
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_12 :
    m9t10_04ba_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_13 :
    m9t10_04ba_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_14 :
    m9t10_04ba_odBoxOk 19
      ⟨121, 129, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_15 :
    m9t10_04ba_odBoxOk 19
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_16 :
    m9t10_04ba_odBoxOk 19
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_17 :
    m9t10_04ba_odBoxOk 19
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_18 :
    m9t10_04ba_odBoxOk 19
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_19 :
    m9t10_04ba_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_20 :
    m9t10_04ba_odBoxOk 19
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od19_21 :
    m9t10_04ba_odBoxOk 19
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 19
      48 1 20 1 m9t10_04ba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od19_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od20_0 :
    m9t10_04ba_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_1 :
    m9t10_04ba_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_2 :
    m9t10_04ba_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_3 :
    m9t10_04ba_odBoxOk 20
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_4 :
    m9t10_04ba_odBoxOk 20
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_5 :
    m9t10_04ba_odBoxOk 20
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_6 :
    m9t10_04ba_odBoxOk 20
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_7 :
    m9t10_04ba_odBoxOk 20
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_8 :
    m9t10_04ba_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_9 :
    m9t10_04ba_odBoxOk 20
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_10 :
    m9t10_04ba_odBoxOk 20
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_11 :
    m9t10_04ba_odBoxOk 20
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_12 :
    m9t10_04ba_odBoxOk 20
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_13 :
    m9t10_04ba_odBoxOk 20
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_14 :
    m9t10_04ba_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_15 :
    m9t10_04ba_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_16 :
    m9t10_04ba_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_17 :
    m9t10_04ba_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_18 :
    m9t10_04ba_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_19 :
    m9t10_04ba_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_20 :
    m9t10_04ba_odBoxOk 20
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_21 :
    m9t10_04ba_odBoxOk 20
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_22 :
    m9t10_04ba_odBoxOk 20
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_23 :
    m9t10_04ba_odBoxOk 20
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_24 :
    m9t10_04ba_odBoxOk 20
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_25 :
    m9t10_04ba_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_26 :
    m9t10_04ba_odBoxOk 20
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od20_27 :
    m9t10_04ba_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 20
      48 1 21 1 m9t10_04ba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od20_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od21_0 :
    m9t10_04ba_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_1 :
    m9t10_04ba_odBoxOk 21
      ⟨45, 46, 2, 26, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_2 :
    m9t10_04ba_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_3 :
    m9t10_04ba_odBoxOk 21
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_4 :
    m9t10_04ba_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_5 :
    m9t10_04ba_odBoxOk 21
      ⟨49, 51, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_6 :
    m9t10_04ba_odBoxOk 21
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_7 :
    m9t10_04ba_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_8 :
    m9t10_04ba_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_9 :
    m9t10_04ba_odBoxOk 21
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_10 :
    m9t10_04ba_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_11 :
    m9t10_04ba_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_12 :
    m9t10_04ba_odBoxOk 21
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_13 :
    m9t10_04ba_odBoxOk 21
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_14 :
    m9t10_04ba_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_15 :
    m9t10_04ba_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_16 :
    m9t10_04ba_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_17 :
    m9t10_04ba_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_18 :
    m9t10_04ba_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od21_19 :
    m9t10_04ba_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 21
      48 1 22 1 m9t10_04ba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od21_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od22_0 :
    m9t10_04ba_odBoxOk 22
      ⟨46, 47, 2, 25, 11, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_1 :
    m9t10_04ba_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_2 :
    m9t10_04ba_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_3 :
    m9t10_04ba_odBoxOk 22
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_4 :
    m9t10_04ba_odBoxOk 22
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_5 :
    m9t10_04ba_odBoxOk 22
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_6 :
    m9t10_04ba_odBoxOk 22
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_7 :
    m9t10_04ba_odBoxOk 22
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_8 :
    m9t10_04ba_odBoxOk 22
      ⟨27, 28, 1, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_9 :
    m9t10_04ba_odBoxOk 22
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_10 :
    m9t10_04ba_odBoxOk 22
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_11 :
    m9t10_04ba_odBoxOk 22
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_12 :
    m9t10_04ba_odBoxOk 22
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_13 :
    m9t10_04ba_odBoxOk 22
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_14 :
    m9t10_04ba_odBoxOk 22
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_15 :
    m9t10_04ba_odBoxOk 22
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_16 :
    m9t10_04ba_odBoxOk 22
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_17 :
    m9t10_04ba_odBoxOk 22
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_18 :
    m9t10_04ba_odBoxOk 22
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_19 :
    m9t10_04ba_odBoxOk 22
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_20 :
    m9t10_04ba_odBoxOk 22
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_21 :
    m9t10_04ba_odBoxOk 22
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_22 :
    m9t10_04ba_odBoxOk 22
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_23 :
    m9t10_04ba_odBoxOk 22
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_24 :
    m9t10_04ba_odBoxOk 22
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od22_25 :
    m9t10_04ba_odBoxOk 22
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 22
      48 1 23 1 m9t10_04ba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od22_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od23_0 :
    m9t10_04ba_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_1 :
    m9t10_04ba_odBoxOk 23
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_2 :
    m9t10_04ba_odBoxOk 23
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_3 :
    m9t10_04ba_odBoxOk 23
      ⟨51, 53, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_4 :
    m9t10_04ba_odBoxOk 23
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_5 :
    m9t10_04ba_odBoxOk 23
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_6 :
    m9t10_04ba_odBoxOk 23
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_7 :
    m9t10_04ba_odBoxOk 23
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_8 :
    m9t10_04ba_odBoxOk 23
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_9 :
    m9t10_04ba_odBoxOk 23
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_10 :
    m9t10_04ba_odBoxOk 23
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_11 :
    m9t10_04ba_odBoxOk 23
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_12 :
    m9t10_04ba_odBoxOk 23
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_13 :
    m9t10_04ba_odBoxOk 23
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_14 :
    m9t10_04ba_odBoxOk 23
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_15 :
    m9t10_04ba_odBoxOk 23
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od23_16 :
    m9t10_04ba_odBoxOk 23
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 23
      48 1 24 1 m9t10_04ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od23_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04ba_od24_0 :
    m9t10_04ba_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_1 :
    m9t10_04ba_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_2 :
    m9t10_04ba_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_3 :
    m9t10_04ba_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_4 :
    m9t10_04ba_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_5 :
    m9t10_04ba_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_6 :
    m9t10_04ba_odBoxOk 24
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_7 :
    m9t10_04ba_odBoxOk 24
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_8 :
    m9t10_04ba_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_9 :
    m9t10_04ba_odBoxOk 24
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_10 :
    m9t10_04ba_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_11 :
    m9t10_04ba_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_12 :
    m9t10_04ba_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_13 :
    m9t10_04ba_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_14 :
    m9t10_04ba_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_15 :
    m9t10_04ba_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_16 :
    m9t10_04ba_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_17 :
    m9t10_04ba_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_18 :
    m9t10_04ba_odBoxOk 24
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_19 :
    m9t10_04ba_odBoxOk 24
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_20 :
    m9t10_04ba_odBoxOk 24
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_21 :
    m9t10_04ba_odBoxOk 24
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04ba_od24_22 :
    m9t10_04ba_odBoxOk 24
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04ba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04ba_pPos m9t10_04ba_pNeg m9t10_04ba_pPosCol m9t10_04ba_pNegCol
      2066 2067 5608 5610 4000 24
      48 1 25 1 m9t10_04ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04ba_od24_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
