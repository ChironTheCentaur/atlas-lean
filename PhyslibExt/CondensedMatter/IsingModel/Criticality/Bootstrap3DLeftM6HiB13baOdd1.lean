/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13baCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5145, 0.5170] x [1.18125, 1.190625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..13]` for `lm6HiB13ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13ba_od5_0 :
    lm6HiB13ba_odBoxOk 5 ⟨24, 25, 4, 34, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_1 :
    lm6HiB13ba_odBoxOk 5 ⟨25, 26, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_2 :
    lm6HiB13ba_odBoxOk 5 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_3 :
    lm6HiB13ba_odBoxOk 5 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_4 :
    lm6HiB13ba_odBoxOk 5 ⟨54, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_5 :
    lm6HiB13ba_odBoxOk 5 ⟨55, 56, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_6 :
    lm6HiB13ba_odBoxOk 5 ⟨56, 57, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_7 :
    lm6HiB13ba_odBoxOk 5 ⟨57, 59, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_8 :
    lm6HiB13ba_odBoxOk 5 ⟨59, 61, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_9 :
    lm6HiB13ba_odBoxOk 5 ⟨61, 63, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_10 :
    lm6HiB13ba_odBoxOk 5 ⟨63, 67, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_11 :
    lm6HiB13ba_odBoxOk 5 ⟨67, 71, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_12 :
    lm6HiB13ba_odBoxOk 5 ⟨71, 75, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_13 :
    lm6HiB13ba_odBoxOk 5 ⟨75, 83, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_14 :
    lm6HiB13ba_odBoxOk 5 ⟨83, 91, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_15 :
    lm6HiB13ba_odBoxOk 5 ⟨91, 99, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_16 :
    lm6HiB13ba_odBoxOk 5 ⟨99, 107, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_17 :
    lm6HiB13ba_odBoxOk 5 ⟨107, 123, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_18 :
    lm6HiB13ba_odBoxOk 5 ⟨123, 139, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_19 :
    lm6HiB13ba_odBoxOk 5 ⟨139, 155, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_20 :
    lm6HiB13ba_odBoxOk 5 ⟨155, 171, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_21 :
    lm6HiB13ba_odBoxOk 5 ⟨171, 187, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_22 :
    lm6HiB13ba_odBoxOk 5 ⟨187, 219, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_23 :
    lm6HiB13ba_odBoxOk 5 ⟨219, 251, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_24 :
    lm6HiB13ba_odBoxOk 5 ⟨251, 283, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_25 :
    lm6HiB13ba_odBoxOk 5 ⟨283, 315, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od5_26 :
    lm6HiB13ba_odBoxOk 5 ⟨315, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 5
      40 1 6 1 lm6HiB13ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od5_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od6_0 :
    lm6HiB13ba_odBoxOk 6 ⟨28, 29, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_1 :
    lm6HiB13ba_odBoxOk 6 ⟨29, 31, 4, 33, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_2 :
    lm6HiB13ba_odBoxOk 6 ⟨31, 32, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_3 :
    lm6HiB13ba_odBoxOk 6 ⟨16, 17, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_4 :
    lm6HiB13ba_odBoxOk 6 ⟨17, 18, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_5 :
    lm6HiB13ba_odBoxOk 6 ⟨18, 19, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_6 :
    lm6HiB13ba_odBoxOk 6 ⟨19, 21, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_7 :
    lm6HiB13ba_odBoxOk 6 ⟨21, 23, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_8 :
    lm6HiB13ba_odBoxOk 6 ⟨23, 25, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_9 :
    lm6HiB13ba_odBoxOk 6 ⟨25, 27, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_10 :
    lm6HiB13ba_odBoxOk 6 ⟨27, 31, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_11 :
    lm6HiB13ba_odBoxOk 6 ⟨31, 35, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_12 :
    lm6HiB13ba_odBoxOk 6 ⟨35, 39, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_13 :
    lm6HiB13ba_odBoxOk 6 ⟨39, 43, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_14 :
    lm6HiB13ba_odBoxOk 6 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_15 :
    lm6HiB13ba_odBoxOk 6 ⟨47, 55, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_16 :
    lm6HiB13ba_odBoxOk 6 ⟨55, 63, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_17 :
    lm6HiB13ba_odBoxOk 6 ⟨63, 71, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_18 :
    lm6HiB13ba_odBoxOk 6 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od6_19 :
    lm6HiB13ba_odBoxOk 6 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 6
      40 1 7 1 lm6HiB13ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od6_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od7_0 :
    lm6HiB13ba_odBoxOk 7 ⟨32, 33, 4, 32, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_1 :
    lm6HiB13ba_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_2 :
    lm6HiB13ba_odBoxOk 7 ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_3 :
    lm6HiB13ba_odBoxOk 7 ⟨69, 70, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_4 :
    lm6HiB13ba_odBoxOk 7 ⟨70, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_5 :
    lm6HiB13ba_odBoxOk 7 ⟨71, 72, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_6 :
    lm6HiB13ba_odBoxOk 7 ⟨36, 37, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_7 :
    lm6HiB13ba_odBoxOk 7 ⟨37, 38, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_8 :
    lm6HiB13ba_odBoxOk 7 ⟨38, 39, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_9 :
    lm6HiB13ba_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_10 :
    lm6HiB13ba_odBoxOk 7 ⟨41, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_11 :
    lm6HiB13ba_odBoxOk 7 ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_12 :
    lm6HiB13ba_odBoxOk 7 ⟨45, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_13 :
    lm6HiB13ba_odBoxOk 7 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_14 :
    lm6HiB13ba_odBoxOk 7 ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_15 :
    lm6HiB13ba_odBoxOk 7 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_16 :
    lm6HiB13ba_odBoxOk 7 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_17 :
    lm6HiB13ba_odBoxOk 7 ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_18 :
    lm6HiB13ba_odBoxOk 7 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_19 :
    lm6HiB13ba_odBoxOk 7 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_20 :
    lm6HiB13ba_odBoxOk 7 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_21 :
    lm6HiB13ba_odBoxOk 7 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_22 :
    lm6HiB13ba_odBoxOk 7 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_23 :
    lm6HiB13ba_odBoxOk 7 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od7_24 :
    lm6HiB13ba_odBoxOk 7 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 7
      40 1 8 1 lm6HiB13ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od7_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od8_0 :
    lm6HiB13ba_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_1 :
    lm6HiB13ba_odBoxOk 8 ⟨37, 39, 4, 31, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_2 :
    lm6HiB13ba_odBoxOk 8 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_3 :
    lm6HiB13ba_odBoxOk 8 ⟨41, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_4 :
    lm6HiB13ba_odBoxOk 8 ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_5 :
    lm6HiB13ba_odBoxOk 8 ⟨45, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_6 :
    lm6HiB13ba_odBoxOk 8 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_7 :
    lm6HiB13ba_odBoxOk 8 ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_8 :
    lm6HiB13ba_odBoxOk 8 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_9 :
    lm6HiB13ba_odBoxOk 8 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_10 :
    lm6HiB13ba_odBoxOk 8 ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_11 :
    lm6HiB13ba_odBoxOk 8 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_12 :
    lm6HiB13ba_odBoxOk 8 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_13 :
    lm6HiB13ba_odBoxOk 8 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_14 :
    lm6HiB13ba_odBoxOk 8 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_15 :
    lm6HiB13ba_odBoxOk 8 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_16 :
    lm6HiB13ba_odBoxOk 8 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od8_17 :
    lm6HiB13ba_odBoxOk 8 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 8
      40 1 9 1 lm6HiB13ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od9_0 :
    lm6HiB13ba_odBoxOk 9 ⟨40, 41, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_1 :
    lm6HiB13ba_odBoxOk 9 ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_2 :
    lm6HiB13ba_odBoxOk 9 ⟨84, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_3 :
    lm6HiB13ba_odBoxOk 9 ⟨85, 86, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_4 :
    lm6HiB13ba_odBoxOk 9 ⟨43, 44, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_5 :
    lm6HiB13ba_odBoxOk 9 ⟨44, 45, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_6 :
    lm6HiB13ba_odBoxOk 9 ⟨45, 46, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_7 :
    lm6HiB13ba_odBoxOk 9 ⟨23, 24, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_8 :
    lm6HiB13ba_odBoxOk 9 ⟨24, 25, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_9 :
    lm6HiB13ba_odBoxOk 9 ⟨25, 26, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_10 :
    lm6HiB13ba_odBoxOk 9 ⟨13, 14, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_11 :
    lm6HiB13ba_odBoxOk 9 ⟨14, 15, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_12 :
    lm6HiB13ba_odBoxOk 9 ⟨15, 16, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_13 :
    lm6HiB13ba_odBoxOk 9 ⟨16, 17, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_14 :
    lm6HiB13ba_odBoxOk 9 ⟨17, 19, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_15 :
    lm6HiB13ba_odBoxOk 9 ⟨19, 21, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_16 :
    lm6HiB13ba_odBoxOk 9 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_17 :
    lm6HiB13ba_odBoxOk 9 ⟨23, 25, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_18 :
    lm6HiB13ba_odBoxOk 9 ⟨25, 27, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_19 :
    lm6HiB13ba_odBoxOk 9 ⟨27, 31, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_20 :
    lm6HiB13ba_odBoxOk 9 ⟨31, 35, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_21 :
    lm6HiB13ba_odBoxOk 9 ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od9_22 :
    lm6HiB13ba_odBoxOk 9 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 9
      40 1 10 1 lm6HiB13ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od10_0 :
    lm6HiB13ba_odBoxOk 10 ⟨44, 45, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_1 :
    lm6HiB13ba_odBoxOk 10 ⟨45, 47, 4, 29, 8, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_2 :
    lm6HiB13ba_odBoxOk 10 ⟨47, 49, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_3 :
    lm6HiB13ba_odBoxOk 10 ⟨49, 51, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_4 :
    lm6HiB13ba_odBoxOk 10 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_5 :
    lm6HiB13ba_odBoxOk 10 ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_6 :
    lm6HiB13ba_odBoxOk 10 ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_7 :
    lm6HiB13ba_odBoxOk 10 ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_8 :
    lm6HiB13ba_odBoxOk 10 ⟨65, 73, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_9 :
    lm6HiB13ba_odBoxOk 10 ⟨73, 81, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_10 :
    lm6HiB13ba_odBoxOk 10 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_11 :
    lm6HiB13ba_odBoxOk 10 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_12 :
    lm6HiB13ba_odBoxOk 10 ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_13 :
    lm6HiB13ba_odBoxOk 10 ⟨105, 121, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_14 :
    lm6HiB13ba_odBoxOk 10 ⟨121, 137, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_15 :
    lm6HiB13ba_odBoxOk 10 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od10_16 :
    lm6HiB13ba_odBoxOk 10 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 10
      40 1 11 1 lm6HiB13ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od11_0 :
    lm6HiB13ba_odBoxOk 11 ⟨48, 49, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_1 :
    lm6HiB13ba_odBoxOk 11 ⟨49, 50, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_2 :
    lm6HiB13ba_odBoxOk 11 ⟨100, 101, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_3 :
    lm6HiB13ba_odBoxOk 11 ⟨101, 103, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_4 :
    lm6HiB13ba_odBoxOk 11 ⟨103, 105, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_5 :
    lm6HiB13ba_odBoxOk 11 ⟨105, 107, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_6 :
    lm6HiB13ba_odBoxOk 11 ⟨107, 111, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_7 :
    lm6HiB13ba_odBoxOk 11 ⟨111, 115, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_8 :
    lm6HiB13ba_odBoxOk 11 ⟨115, 119, 8, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_9 :
    lm6HiB13ba_odBoxOk 11 ⟨119, 127, 8, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_10 :
    lm6HiB13ba_odBoxOk 11 ⟨127, 135, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_11 :
    lm6HiB13ba_odBoxOk 11 ⟨135, 143, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_12 :
    lm6HiB13ba_odBoxOk 11 ⟨143, 159, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_13 :
    lm6HiB13ba_odBoxOk 11 ⟨159, 175, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_14 :
    lm6HiB13ba_odBoxOk 11 ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_15 :
    lm6HiB13ba_odBoxOk 11 ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_16 :
    lm6HiB13ba_odBoxOk 11 ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_17 :
    lm6HiB13ba_odBoxOk 11 ⟨223, 255, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_18 :
    lm6HiB13ba_odBoxOk 11 ⟨255, 287, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_19 :
    lm6HiB13ba_odBoxOk 11 ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od11_20 :
    lm6HiB13ba_odBoxOk 11 ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 11
      40 1 12 1 lm6HiB13ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od11_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od12_0 :
    lm6HiB13ba_odBoxOk 12 ⟨26, 27, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_1 :
    lm6HiB13ba_odBoxOk 12 ⟨54, 55, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_2 :
    lm6HiB13ba_odBoxOk 12 ⟨55, 57, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_3 :
    lm6HiB13ba_odBoxOk 12 ⟨57, 59, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_4 :
    lm6HiB13ba_odBoxOk 12 ⟨59, 63, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_5 :
    lm6HiB13ba_odBoxOk 12 ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_6 :
    lm6HiB13ba_odBoxOk 12 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_7 :
    lm6HiB13ba_odBoxOk 12 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_8 :
    lm6HiB13ba_odBoxOk 12 ⟨75, 83, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_9 :
    lm6HiB13ba_odBoxOk 12 ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_10 :
    lm6HiB13ba_odBoxOk 12 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_11 :
    lm6HiB13ba_odBoxOk 12 ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_12 :
    lm6HiB13ba_odBoxOk 12 ⟨107, 123, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_13 :
    lm6HiB13ba_odBoxOk 12 ⟨123, 139, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_14 :
    lm6HiB13ba_odBoxOk 12 ⟨139, 155, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od12_15 :
    lm6HiB13ba_odBoxOk 12 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 12
      40 1 13 1 lm6HiB13ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB13ba_od13_0 :
    lm6HiB13ba_odBoxOk 13 ⟨56, 57, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_1 :
    lm6HiB13ba_odBoxOk 13 ⟨57, 59, 4, 26, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_2 :
    lm6HiB13ba_odBoxOk 13 ⟨59, 60, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_3 :
    lm6HiB13ba_odBoxOk 13 ⟨60, 61, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_4 :
    lm6HiB13ba_odBoxOk 13 ⟨61, 63, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_5 :
    lm6HiB13ba_odBoxOk 13 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_6 :
    lm6HiB13ba_odBoxOk 13 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_7 :
    lm6HiB13ba_odBoxOk 13 ⟨67, 71, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_8 :
    lm6HiB13ba_odBoxOk 13 ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_9 :
    lm6HiB13ba_odBoxOk 13 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_10 :
    lm6HiB13ba_odBoxOk 13 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_11 :
    lm6HiB13ba_odBoxOk 13 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_12 :
    lm6HiB13ba_odBoxOk 13 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_13 :
    lm6HiB13ba_odBoxOk 13 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_14 :
    lm6HiB13ba_odBoxOk 13 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_15 :
    lm6HiB13ba_odBoxOk 13 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_16 :
    lm6HiB13ba_odBoxOk 13 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB13ba_od13_17 :
    lm6HiB13ba_odBoxOk 13 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB13ba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13ba_pPos lm6HiB13ba_pNeg
      lm6HiB13ba_pPosCol lm6HiB13ba_pNegCol 4116 4136 9450 9525 8000 13
      40 1 14 1 lm6HiB13ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB13ba_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
