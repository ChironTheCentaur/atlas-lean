/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB10Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [0.7000, 0.7500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `lm6LoB10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB10_od0_0 :
    lm6LoB10_odBoxOk 0 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_1 :
    lm6LoB10_odBoxOk 0 ⟨25, 27, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_2 :
    lm6LoB10_odBoxOk 0 ⟨27, 29, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_3 :
    lm6LoB10_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_4 :
    lm6LoB10_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_5 :
    lm6LoB10_odBoxOk 0 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_6 :
    lm6LoB10_odBoxOk 0 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_7 :
    lm6LoB10_odBoxOk 0 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_8 :
    lm6LoB10_odBoxOk 0 ⟨39, 41, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_9 :
    lm6LoB10_odBoxOk 0 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_10 :
    lm6LoB10_odBoxOk 0 ⟨43, 47, 8, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_11 :
    lm6LoB10_odBoxOk 0 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_12 :
    lm6LoB10_odBoxOk 0 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_13 :
    lm6LoB10_odBoxOk 0 ⟨55, 59, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_14 :
    lm6LoB10_odBoxOk 0 ⟨59, 67, 8, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_15 :
    lm6LoB10_odBoxOk 0 ⟨67, 75, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_16 :
    lm6LoB10_odBoxOk 0 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_17 :
    lm6LoB10_odBoxOk 0 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_18 :
    lm6LoB10_odBoxOk 0 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_19 :
    lm6LoB10_odBoxOk 0 ⟨99, 115, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_20 :
    lm6LoB10_odBoxOk 0 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_21 :
    lm6LoB10_odBoxOk 0 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od0_22 :
    lm6LoB10_odBoxOk 0 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB10_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB10_pPos lm6LoB10_pNeg
      lm6LoB10_pPosCol lm6LoB10_pNegCol 1029 1034 1400 1500 2000 0
      20 1 3 1 lm6LoB10_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB10_od1_0 :
    lm6LoB10_odBoxOk 1 ⟨32, 33, 16, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_1 :
    lm6LoB10_odBoxOk 1 ⟨33, 34, 16, 18, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_2 :
    lm6LoB10_odBoxOk 1 ⟨34, 35, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_3 :
    lm6LoB10_odBoxOk 1 ⟨35, 37, 16, 18, 10, 5, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_4 :
    lm6LoB10_odBoxOk 1 ⟨37, 39, 16, 18, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_5 :
    lm6LoB10_odBoxOk 1 ⟨39, 41, 16, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_6 :
    lm6LoB10_odBoxOk 1 ⟨41, 42, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_7 :
    lm6LoB10_odBoxOk 1 ⟨21, 22, 8, 18, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_8 :
    lm6LoB10_odBoxOk 1 ⟨22, 23, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_9 :
    lm6LoB10_odBoxOk 1 ⟨23, 24, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_10 :
    lm6LoB10_odBoxOk 1 ⟨24, 25, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_11 :
    lm6LoB10_odBoxOk 1 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_12 :
    lm6LoB10_odBoxOk 1 ⟨26, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_13 :
    lm6LoB10_odBoxOk 1 ⟨27, 28, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_14 :
    lm6LoB10_odBoxOk 1 ⟨28, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_15 :
    lm6LoB10_odBoxOk 1 ⟨29, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_16 :
    lm6LoB10_odBoxOk 1 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_17 :
    lm6LoB10_odBoxOk 1 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_18 :
    lm6LoB10_odBoxOk 1 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_19 :
    lm6LoB10_odBoxOk 1 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_20 :
    lm6LoB10_odBoxOk 1 ⟨39, 43, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_21 :
    lm6LoB10_odBoxOk 1 ⟨43, 47, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_22 :
    lm6LoB10_odBoxOk 1 ⟨47, 51, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_23 :
    lm6LoB10_odBoxOk 1 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_24 :
    lm6LoB10_odBoxOk 1 ⟨55, 63, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_25 :
    lm6LoB10_odBoxOk 1 ⟨63, 71, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_26 :
    lm6LoB10_odBoxOk 1 ⟨71, 79, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_27 :
    lm6LoB10_odBoxOk 1 ⟨79, 87, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_28 :
    lm6LoB10_odBoxOk 1 ⟨87, 95, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_29 :
    lm6LoB10_odBoxOk 1 ⟨95, 111, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_30 :
    lm6LoB10_odBoxOk 1 ⟨111, 127, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_31 :
    lm6LoB10_odBoxOk 1 ⟨127, 143, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od1_32 :
    lm6LoB10_odBoxOk 1 ⟨143, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB10_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB10_pPos lm6LoB10_pNeg
      lm6LoB10_pPosCol lm6LoB10_pNegCol 1029 1034 1400 1500 2000 1
      20 1 2 1 lm6LoB10_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB10_od2_0 :
    lm6LoB10_odBoxOk 2 ⟨48, 49, 16, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_1 :
    lm6LoB10_odBoxOk 2 ⟨49, 50, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_2 :
    lm6LoB10_odBoxOk 2 ⟨50, 51, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_3 :
    lm6LoB10_odBoxOk 2 ⟨51, 53, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_4 :
    lm6LoB10_odBoxOk 2 ⟨53, 55, 16, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_5 :
    lm6LoB10_odBoxOk 2 ⟨55, 57, 16, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_6 :
    lm6LoB10_odBoxOk 2 ⟨57, 59, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_7 :
    lm6LoB10_odBoxOk 2 ⟨59, 63, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_8 :
    lm6LoB10_odBoxOk 2 ⟨63, 67, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_9 :
    lm6LoB10_odBoxOk 2 ⟨67, 71, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_10 :
    lm6LoB10_odBoxOk 2 ⟨71, 75, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_11 :
    lm6LoB10_odBoxOk 2 ⟨75, 79, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_12 :
    lm6LoB10_odBoxOk 2 ⟨79, 83, 16, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_13 :
    lm6LoB10_odBoxOk 2 ⟨83, 87, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_14 :
    lm6LoB10_odBoxOk 2 ⟨87, 91, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_15 :
    lm6LoB10_odBoxOk 2 ⟨91, 99, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_16 :
    lm6LoB10_odBoxOk 2 ⟨99, 107, 16, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_17 :
    lm6LoB10_odBoxOk 2 ⟨107, 115, 16, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_18 :
    lm6LoB10_odBoxOk 2 ⟨115, 123, 16, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_19 :
    lm6LoB10_odBoxOk 2 ⟨123, 139, 16, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_20 :
    lm6LoB10_odBoxOk 2 ⟨139, 155, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_21 :
    lm6LoB10_odBoxOk 2 ⟨155, 171, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_22 :
    lm6LoB10_odBoxOk 2 ⟨171, 187, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_23 :
    lm6LoB10_odBoxOk 2 ⟨187, 219, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_24 :
    lm6LoB10_odBoxOk 2 ⟨219, 251, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_25 :
    lm6LoB10_odBoxOk 2 ⟨251, 283, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB10_od2_26 :
    lm6LoB10_odBoxOk 2 ⟨283, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoB10_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB10_pPos lm6LoB10_pNeg
      lm6LoB10_pPosCol lm6LoB10_pNegCol 1029 1034 1400 1500 2000 2
      20 1 3 1 lm6LoB10_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB10_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
