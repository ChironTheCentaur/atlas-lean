/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM215Core

/-!
# Mixed Odd Continuum Chunk 8 for `[0.5045, 0.5060] x [1.1525, 1.1650]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..17]` for `lm215` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm215_od12_0 :
    lm215_odBoxOk 12 ⟨52, 53, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm215_od12_1 :
    lm215_odBoxOk 12 ⟨53, 54, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm215_od12_2 :
    lm215_odBoxOk 12 ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_3 :
    lm215_odBoxOk 12 ⟨55, 57, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_4 :
    lm215_odBoxOk 12 ⟨57, 59, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_5 :
    lm215_odBoxOk 12 ⟨59, 61, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_6 :
    lm215_odBoxOk 12 ⟨61, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_7 :
    lm215_odBoxOk 12 ⟨63, 65, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_8 :
    lm215_odBoxOk 12 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_9 :
    lm215_odBoxOk 12 ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_10 :
    lm215_odBoxOk 12 ⟨69, 73, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_11 :
    lm215_odBoxOk 12 ⟨73, 77, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_12 :
    lm215_odBoxOk 12 ⟨77, 81, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_13 :
    lm215_odBoxOk 12 ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_14 :
    lm215_odBoxOk 12 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_15 :
    lm215_odBoxOk 12 ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_16 :
    lm215_odBoxOk 12 ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_17 :
    lm215_odBoxOk 12 ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_18 :
    lm215_odBoxOk 12 ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_19 :
    lm215_odBoxOk 12 ⟨105, 113, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_20 :
    lm215_odBoxOk 12 ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_21 :
    lm215_odBoxOk 12 ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_22 :
    lm215_odBoxOk 12 ⟨129, 137, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_23 :
    lm215_odBoxOk 12 ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_24 :
    lm215_odBoxOk 12 ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od12_25 :
    lm215_odBoxOk 12 ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 12
      40 1 13 1 lm215_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od12_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm215_od13_0 :
    lm215_odBoxOk 13 ⟨28, 29, 2, 26, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm215_od13_1 :
    lm215_odBoxOk 13 ⟨29, 30, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_2 :
    lm215_odBoxOk 13 ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_3 :
    lm215_odBoxOk 13 ⟨31, 33, 2, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_4 :
    lm215_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_5 :
    lm215_odBoxOk 13 ⟨35, 37, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_6 :
    lm215_odBoxOk 13 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_7 :
    lm215_odBoxOk 13 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_8 :
    lm215_odBoxOk 13 ⟨41, 45, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_9 :
    lm215_odBoxOk 13 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_10 :
    lm215_odBoxOk 13 ⟨49, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_11 :
    lm215_odBoxOk 13 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_12 :
    lm215_odBoxOk 13 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_13 :
    lm215_odBoxOk 13 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_14 :
    lm215_odBoxOk 13 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_15 :
    lm215_odBoxOk 13 ⟨69, 77, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od13_16 :
    lm215_odBoxOk 13 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 13
      40 1 14 1 lm215_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm215_od14_0 :
    lm215_odBoxOk 14 ⟨30, 31, 2, 25, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm215_od14_1 :
    lm215_odBoxOk 14 ⟨62, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_2 :
    lm215_odBoxOk 14 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_3 :
    lm215_odBoxOk 14 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_4 :
    lm215_odBoxOk 14 ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_5 :
    lm215_odBoxOk 14 ⟨69, 71, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_6 :
    lm215_odBoxOk 14 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_7 :
    lm215_odBoxOk 14 ⟨73, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_8 :
    lm215_odBoxOk 14 ⟨75, 79, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_9 :
    lm215_odBoxOk 14 ⟨79, 83, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_10 :
    lm215_odBoxOk 14 ⟨83, 87, 4, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_11 :
    lm215_odBoxOk 14 ⟨87, 91, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_12 :
    lm215_odBoxOk 14 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_13 :
    lm215_odBoxOk 14 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_14 :
    lm215_odBoxOk 14 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_15 :
    lm215_odBoxOk 14 ⟨103, 107, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_16 :
    lm215_odBoxOk 14 ⟨107, 115, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_17 :
    lm215_odBoxOk 14 ⟨115, 123, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_18 :
    lm215_odBoxOk 14 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_19 :
    lm215_odBoxOk 14 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_20 :
    lm215_odBoxOk 14 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_21 :
    lm215_odBoxOk 14 ⟨294, 307, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od14_22 :
    lm215_odBoxOk 14 ⟨307, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 14
      40 1 15 1 lm215_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od14_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm215_od15_0 :
    lm215_odBoxOk 15 ⟨32, 33, 2, 24, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm215_od15_1 :
    lm215_odBoxOk 15 ⟨33, 34, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_2 :
    lm215_odBoxOk 15 ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_3 :
    lm215_odBoxOk 15 ⟨35, 37, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_4 :
    lm215_odBoxOk 15 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_5 :
    lm215_odBoxOk 15 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_6 :
    lm215_odBoxOk 15 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_7 :
    lm215_odBoxOk 15 ⟨43, 47, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_8 :
    lm215_odBoxOk 15 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_9 :
    lm215_odBoxOk 15 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_10 :
    lm215_odBoxOk 15 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_11 :
    lm215_odBoxOk 15 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_12 :
    lm215_odBoxOk 15 ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_13 :
    lm215_odBoxOk 15 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_14 :
    lm215_odBoxOk 15 ⟨71, 79, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od15_15 :
    lm215_odBoxOk 15 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 15
      40 1 16 1 lm215_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm215_od16_0 :
    lm215_odBoxOk 16 ⟨34, 35, 2, 23, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm215_od16_1 :
    lm215_odBoxOk 16 ⟨35, 36, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_2 :
    lm215_odBoxOk 16 ⟨36, 37, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_3 :
    lm215_odBoxOk 16 ⟨37, 38, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_4 :
    lm215_odBoxOk 16 ⟨38, 39, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_5 :
    lm215_odBoxOk 16 ⟨39, 40, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_6 :
    lm215_odBoxOk 16 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_7 :
    lm215_odBoxOk 16 ⟨41, 43, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_8 :
    lm215_odBoxOk 16 ⟨43, 45, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_9 :
    lm215_odBoxOk 16 ⟨45, 47, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_10 :
    lm215_odBoxOk 16 ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_11 :
    lm215_odBoxOk 16 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_12 :
    lm215_odBoxOk 16 ⟨51, 53, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_13 :
    lm215_odBoxOk 16 ⟨53, 55, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_14 :
    lm215_odBoxOk 16 ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_15 :
    lm215_odBoxOk 16 ⟨57, 61, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_16 :
    lm215_odBoxOk 16 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_17 :
    lm215_odBoxOk 16 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_18 :
    lm215_odBoxOk 16 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_19 :
    lm215_odBoxOk 16 ⟨146, 153, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od16_20 :
    lm215_odBoxOk 16 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 16
      40 1 17 1 lm215_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od16_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm215_od17_0 :
    lm215_odBoxOk 17 ⟨36, 37, 2, 22, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm215_od17_1 :
    lm215_odBoxOk 17 ⟨37, 38, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_2 :
    lm215_odBoxOk 17 ⟨19, 20, 1, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_3 :
    lm215_odBoxOk 17 ⟨20, 21, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_4 :
    lm215_odBoxOk 17 ⟨21, 22, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_5 :
    lm215_odBoxOk 17 ⟨22, 24, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_6 :
    lm215_odBoxOk 17 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_7 :
    lm215_odBoxOk 17 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_8 :
    lm215_odBoxOk 17 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_9 :
    lm215_odBoxOk 17 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_10 :
    lm215_odBoxOk 17 ⟨32, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_11 :
    lm215_odBoxOk 17 ⟨34, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm215_od17_12 :
    lm215_odBoxOk 17 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm215_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_pPos lm215_pNeg
      lm215_pPosCol lm215_pNegCol 1009 1012 2305 2330 2000 17
      40 1 18 1 lm215_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm215_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
