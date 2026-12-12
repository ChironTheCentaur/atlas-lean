/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01bCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5060, 0.5090] x [0.7750, 0.8000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..3]` for `lm3LoB01b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB01b_od0_0 :
    lm3LoB01b_odBoxOk 0 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_1 :
    lm3LoB01b_odBoxOk 0 ⟨25, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_2 :
    lm3LoB01b_odBoxOk 0 ⟨27, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_3 :
    lm3LoB01b_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_4 :
    lm3LoB01b_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_5 :
    lm3LoB01b_odBoxOk 0 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_6 :
    lm3LoB01b_odBoxOk 0 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_7 :
    lm3LoB01b_odBoxOk 0 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_8 :
    lm3LoB01b_odBoxOk 0 ⟨39, 41, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_9 :
    lm3LoB01b_odBoxOk 0 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_10 :
    lm3LoB01b_odBoxOk 0 ⟨43, 45, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_11 :
    lm3LoB01b_odBoxOk 0 ⟨45, 49, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_12 :
    lm3LoB01b_odBoxOk 0 ⟨49, 53, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_13 :
    lm3LoB01b_odBoxOk 0 ⟨53, 57, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_14 :
    lm3LoB01b_odBoxOk 0 ⟨57, 61, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_15 :
    lm3LoB01b_odBoxOk 0 ⟨61, 69, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_16 :
    lm3LoB01b_odBoxOk 0 ⟨69, 77, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_17 :
    lm3LoB01b_odBoxOk 0 ⟨77, 85, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_18 :
    lm3LoB01b_odBoxOk 0 ⟨85, 93, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_19 :
    lm3LoB01b_odBoxOk 0 ⟨93, 109, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_20 :
    lm3LoB01b_odBoxOk 0 ⟨109, 125, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_21 :
    lm3LoB01b_odBoxOk 0 ⟨125, 141, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od0_22 :
    lm3LoB01b_odBoxOk 0 ⟨141, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB01b_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01b_pPos lm3LoB01b_pNeg
      lm3LoB01b_pPosCol lm3LoB01b_pNegCol 506 509 775 800 1000 0
      20 1 3 1 lm3LoB01b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB01b_od1_0 :
    lm3LoB01b_odBoxOk 1 ⟨32, 33, 16, 18, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_1 :
    lm3LoB01b_odBoxOk 1 ⟨33, 34, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_2 :
    lm3LoB01b_odBoxOk 1 ⟨34, 35, 16, 18, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_3 :
    lm3LoB01b_odBoxOk 1 ⟨35, 37, 16, 18, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_4 :
    lm3LoB01b_odBoxOk 1 ⟨37, 39, 16, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_5 :
    lm3LoB01b_odBoxOk 1 ⟨39, 41, 16, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_6 :
    lm3LoB01b_odBoxOk 1 ⟨41, 42, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_7 :
    lm3LoB01b_odBoxOk 1 ⟨21, 22, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_8 :
    lm3LoB01b_odBoxOk 1 ⟨22, 23, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_9 :
    lm3LoB01b_odBoxOk 1 ⟨23, 24, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_10 :
    lm3LoB01b_odBoxOk 1 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_11 :
    lm3LoB01b_odBoxOk 1 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_12 :
    lm3LoB01b_odBoxOk 1 ⟨26, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_13 :
    lm3LoB01b_odBoxOk 1 ⟨27, 28, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_14 :
    lm3LoB01b_odBoxOk 1 ⟨28, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_15 :
    lm3LoB01b_odBoxOk 1 ⟨29, 31, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_16 :
    lm3LoB01b_odBoxOk 1 ⟨31, 33, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_17 :
    lm3LoB01b_odBoxOk 1 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_18 :
    lm3LoB01b_odBoxOk 1 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_19 :
    lm3LoB01b_odBoxOk 1 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_20 :
    lm3LoB01b_odBoxOk 1 ⟨39, 43, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_21 :
    lm3LoB01b_odBoxOk 1 ⟨43, 47, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_22 :
    lm3LoB01b_odBoxOk 1 ⟨47, 51, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_23 :
    lm3LoB01b_odBoxOk 1 ⟨51, 55, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_24 :
    lm3LoB01b_odBoxOk 1 ⟨55, 63, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_25 :
    lm3LoB01b_odBoxOk 1 ⟨63, 71, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_26 :
    lm3LoB01b_odBoxOk 1 ⟨71, 79, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_27 :
    lm3LoB01b_odBoxOk 1 ⟨79, 87, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_28 :
    lm3LoB01b_odBoxOk 1 ⟨87, 95, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_29 :
    lm3LoB01b_odBoxOk 1 ⟨95, 111, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_30 :
    lm3LoB01b_odBoxOk 1 ⟨111, 127, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_31 :
    lm3LoB01b_odBoxOk 1 ⟨127, 143, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od1_32 :
    lm3LoB01b_odBoxOk 1 ⟨143, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB01b_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01b_pPos lm3LoB01b_pNeg
      lm3LoB01b_pPosCol lm3LoB01b_pNegCol 506 509 775 800 1000 1
      20 1 2 1 lm3LoB01b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB01b_od2_0 :
    lm3LoB01b_odBoxOk 2 ⟨48, 49, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_1 :
    lm3LoB01b_odBoxOk 2 ⟨49, 50, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_2 :
    lm3LoB01b_odBoxOk 2 ⟨25, 26, 8, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_3 :
    lm3LoB01b_odBoxOk 2 ⟨26, 27, 8, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_4 :
    lm3LoB01b_odBoxOk 2 ⟨27, 28, 8, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_5 :
    lm3LoB01b_odBoxOk 2 ⟨28, 29, 8, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_6 :
    lm3LoB01b_odBoxOk 2 ⟨29, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_7 :
    lm3LoB01b_odBoxOk 2 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_8 :
    lm3LoB01b_odBoxOk 2 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_9 :
    lm3LoB01b_odBoxOk 2 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_10 :
    lm3LoB01b_odBoxOk 2 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_11 :
    lm3LoB01b_odBoxOk 2 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_12 :
    lm3LoB01b_odBoxOk 2 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_13 :
    lm3LoB01b_odBoxOk 2 ⟨43, 45, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_14 :
    lm3LoB01b_odBoxOk 2 ⟨45, 49, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_15 :
    lm3LoB01b_odBoxOk 2 ⟨49, 53, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_16 :
    lm3LoB01b_odBoxOk 2 ⟨53, 57, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_17 :
    lm3LoB01b_odBoxOk 2 ⟨57, 61, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_18 :
    lm3LoB01b_odBoxOk 2 ⟨61, 69, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_19 :
    lm3LoB01b_odBoxOk 2 ⟨69, 77, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_20 :
    lm3LoB01b_odBoxOk 2 ⟨77, 85, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_21 :
    lm3LoB01b_odBoxOk 2 ⟨85, 93, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_22 :
    lm3LoB01b_odBoxOk 2 ⟨93, 101, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_23 :
    lm3LoB01b_odBoxOk 2 ⟨101, 117, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_24 :
    lm3LoB01b_odBoxOk 2 ⟨117, 133, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_25 :
    lm3LoB01b_odBoxOk 2 ⟨266, 293, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od2_26 :
    lm3LoB01b_odBoxOk 2 ⟨293, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB01b_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01b_pPos lm3LoB01b_pNeg
      lm3LoB01b_pPosCol lm3LoB01b_pNegCol 506 509 775 800 1000 2
      20 1 3 1 lm3LoB01b_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB01b_od3_0 :
    lm3LoB01b_odBoxOk 3 ⟨32, 33, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_1 :
    lm3LoB01b_odBoxOk 3 ⟨33, 34, 8, 16, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_2 :
    lm3LoB01b_odBoxOk 3 ⟨34, 35, 8, 16, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_3 :
    lm3LoB01b_odBoxOk 3 ⟨35, 36, 8, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_4 :
    lm3LoB01b_odBoxOk 3 ⟨36, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_5 :
    lm3LoB01b_odBoxOk 3 ⟨37, 39, 8, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_6 :
    lm3LoB01b_odBoxOk 3 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_7 :
    lm3LoB01b_odBoxOk 3 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_8 :
    lm3LoB01b_odBoxOk 3 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_9 :
    lm3LoB01b_odBoxOk 3 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_10 :
    lm3LoB01b_odBoxOk 3 ⟨51, 55, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_11 :
    lm3LoB01b_odBoxOk 3 ⟨55, 59, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_12 :
    lm3LoB01b_odBoxOk 3 ⟨59, 67, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_13 :
    lm3LoB01b_odBoxOk 3 ⟨67, 75, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_14 :
    lm3LoB01b_odBoxOk 3 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_15 :
    lm3LoB01b_odBoxOk 3 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_16 :
    lm3LoB01b_odBoxOk 3 ⟨91, 107, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_17 :
    lm3LoB01b_odBoxOk 3 ⟨107, 123, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_18 :
    lm3LoB01b_odBoxOk 3 ⟨123, 139, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB01b_od3_19 :
    lm3LoB01b_odBoxOk 3 ⟨139, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB01b_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB01b_pPos lm3LoB01b_pNeg
      lm3LoB01b_pPosCol lm3LoB01b_pNegCol 506 509 775 800 1000 3
      20 1 4 1 lm3LoB01b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB01b_od3_19 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
