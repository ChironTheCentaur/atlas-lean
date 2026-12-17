/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB12Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5145, 0.5170] x [1.12500, 1.16250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..18]` for `lm6HiB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB12_od11_0 :
    lm6HiB12_odBoxOk 11 ⟨48, 49, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_1 :
    lm6HiB12_odBoxOk 11 ⟨49, 50, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_2 :
    lm6HiB12_odBoxOk 11 ⟨100, 101, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_3 :
    lm6HiB12_odBoxOk 11 ⟨101, 103, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_4 :
    lm6HiB12_odBoxOk 11 ⟨103, 105, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_5 :
    lm6HiB12_odBoxOk 11 ⟨105, 107, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_6 :
    lm6HiB12_odBoxOk 11 ⟨107, 111, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_7 :
    lm6HiB12_odBoxOk 11 ⟨111, 115, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_8 :
    lm6HiB12_odBoxOk 11 ⟨115, 119, 8, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_9 :
    lm6HiB12_odBoxOk 11 ⟨119, 127, 8, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_10 :
    lm6HiB12_odBoxOk 11 ⟨127, 135, 8, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_11 :
    lm6HiB12_odBoxOk 11 ⟨135, 143, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_12 :
    lm6HiB12_odBoxOk 11 ⟨143, 159, 8, 23, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_13 :
    lm6HiB12_odBoxOk 11 ⟨159, 175, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_14 :
    lm6HiB12_odBoxOk 11 ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_15 :
    lm6HiB12_odBoxOk 11 ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_16 :
    lm6HiB12_odBoxOk 11 ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_17 :
    lm6HiB12_odBoxOk 11 ⟨223, 255, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_18 :
    lm6HiB12_odBoxOk 11 ⟨255, 287, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_19 :
    lm6HiB12_odBoxOk 11 ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od11_20 :
    lm6HiB12_odBoxOk 11 ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 11
      40 1 12 1 lm6HiB12_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od11_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od12_0 :
    lm6HiB12_odBoxOk 12 ⟨26, 27, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_1 :
    lm6HiB12_odBoxOk 12 ⟨54, 55, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_2 :
    lm6HiB12_odBoxOk 12 ⟨55, 57, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_3 :
    lm6HiB12_odBoxOk 12 ⟨57, 59, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_4 :
    lm6HiB12_odBoxOk 12 ⟨59, 63, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_5 :
    lm6HiB12_odBoxOk 12 ⟨63, 67, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_6 :
    lm6HiB12_odBoxOk 12 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_7 :
    lm6HiB12_odBoxOk 12 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_8 :
    lm6HiB12_odBoxOk 12 ⟨75, 83, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_9 :
    lm6HiB12_odBoxOk 12 ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_10 :
    lm6HiB12_odBoxOk 12 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_11 :
    lm6HiB12_odBoxOk 12 ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_12 :
    lm6HiB12_odBoxOk 12 ⟨107, 123, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_13 :
    lm6HiB12_odBoxOk 12 ⟨123, 139, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_14 :
    lm6HiB12_odBoxOk 12 ⟨139, 155, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od12_15 :
    lm6HiB12_odBoxOk 12 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 12
      40 1 13 1 lm6HiB12_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od13_0 :
    lm6HiB12_odBoxOk 13 ⟨56, 57, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_1 :
    lm6HiB12_odBoxOk 13 ⟨57, 58, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_2 :
    lm6HiB12_odBoxOk 13 ⟨58, 59, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_3 :
    lm6HiB12_odBoxOk 13 ⟨59, 60, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_4 :
    lm6HiB12_odBoxOk 13 ⟨60, 61, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_5 :
    lm6HiB12_odBoxOk 13 ⟨61, 63, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_6 :
    lm6HiB12_odBoxOk 13 ⟨63, 65, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_7 :
    lm6HiB12_odBoxOk 13 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_8 :
    lm6HiB12_odBoxOk 13 ⟨67, 71, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_9 :
    lm6HiB12_odBoxOk 13 ⟨71, 75, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_10 :
    lm6HiB12_odBoxOk 13 ⟨75, 79, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_11 :
    lm6HiB12_odBoxOk 13 ⟨79, 87, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_12 :
    lm6HiB12_odBoxOk 13 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_13 :
    lm6HiB12_odBoxOk 13 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_14 :
    lm6HiB12_odBoxOk 13 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_15 :
    lm6HiB12_odBoxOk 13 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_16 :
    lm6HiB12_odBoxOk 13 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_17 :
    lm6HiB12_odBoxOk 13 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od13_18 :
    lm6HiB12_odBoxOk 13 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 13
      40 1 14 1 lm6HiB12_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od13_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od14_0 :
    lm6HiB12_odBoxOk 14 ⟨30, 31, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_1 :
    lm6HiB12_odBoxOk 14 ⟨62, 63, 4, 25, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_2 :
    lm6HiB12_odBoxOk 14 ⟨63, 65, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_3 :
    lm6HiB12_odBoxOk 14 ⟨65, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_4 :
    lm6HiB12_odBoxOk 14 ⟨67, 71, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_5 :
    lm6HiB12_odBoxOk 14 ⟨71, 75, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_6 :
    lm6HiB12_odBoxOk 14 ⟨75, 79, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_7 :
    lm6HiB12_odBoxOk 14 ⟨79, 87, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_8 :
    lm6HiB12_odBoxOk 14 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_9 :
    lm6HiB12_odBoxOk 14 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_10 :
    lm6HiB12_odBoxOk 14 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_11 :
    lm6HiB12_odBoxOk 14 ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_12 :
    lm6HiB12_odBoxOk 14 ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_13 :
    lm6HiB12_odBoxOk 14 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od14_14 :
    lm6HiB12_odBoxOk 14 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 14
      40 1 15 1 lm6HiB12_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od15_0 :
    lm6HiB12_odBoxOk 15 ⟨64, 65, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_1 :
    lm6HiB12_odBoxOk 15 ⟨65, 67, 4, 24, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_2 :
    lm6HiB12_odBoxOk 15 ⟨67, 68, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_3 :
    lm6HiB12_odBoxOk 15 ⟨34, 35, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_4 :
    lm6HiB12_odBoxOk 15 ⟨35, 36, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_5 :
    lm6HiB12_odBoxOk 15 ⟨36, 37, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_6 :
    lm6HiB12_odBoxOk 15 ⟨37, 39, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_7 :
    lm6HiB12_odBoxOk 15 ⟨39, 41, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_8 :
    lm6HiB12_odBoxOk 15 ⟨41, 43, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_9 :
    lm6HiB12_odBoxOk 15 ⟨43, 47, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_10 :
    lm6HiB12_odBoxOk 15 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_11 :
    lm6HiB12_odBoxOk 15 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_12 :
    lm6HiB12_odBoxOk 15 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_13 :
    lm6HiB12_odBoxOk 15 ⟨59, 67, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_14 :
    lm6HiB12_odBoxOk 15 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od15_15 :
    lm6HiB12_odBoxOk 15 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 15
      40 1 16 1 lm6HiB12_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od15_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od16_0 :
    lm6HiB12_odBoxOk 16 ⟨34, 35, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_1 :
    lm6HiB12_odBoxOk 16 ⟨70, 71, 4, 23, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_2 :
    lm6HiB12_odBoxOk 16 ⟨71, 73, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_3 :
    lm6HiB12_odBoxOk 16 ⟨73, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_4 :
    lm6HiB12_odBoxOk 16 ⟨75, 79, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_5 :
    lm6HiB12_odBoxOk 16 ⟨79, 83, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_6 :
    lm6HiB12_odBoxOk 16 ⟨83, 87, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_7 :
    lm6HiB12_odBoxOk 16 ⟨87, 95, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_8 :
    lm6HiB12_odBoxOk 16 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_9 :
    lm6HiB12_odBoxOk 16 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_10 :
    lm6HiB12_odBoxOk 16 ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_11 :
    lm6HiB12_odBoxOk 16 ⟨119, 135, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_12 :
    lm6HiB12_odBoxOk 16 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od16_13 :
    lm6HiB12_odBoxOk 16 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 16
      40 1 17 1 lm6HiB12_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od17_0 :
    lm6HiB12_odBoxOk 17 ⟨72, 73, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_1 :
    lm6HiB12_odBoxOk 17 ⟨73, 75, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_2 :
    lm6HiB12_odBoxOk 17 ⟨75, 76, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_3 :
    lm6HiB12_odBoxOk 17 ⟨38, 39, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_4 :
    lm6HiB12_odBoxOk 17 ⟨39, 40, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_5 :
    lm6HiB12_odBoxOk 17 ⟨40, 41, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_6 :
    lm6HiB12_odBoxOk 17 ⟨41, 43, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_7 :
    lm6HiB12_odBoxOk 17 ⟨43, 45, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_8 :
    lm6HiB12_odBoxOk 17 ⟨45, 47, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_9 :
    lm6HiB12_odBoxOk 17 ⟨47, 51, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_10 :
    lm6HiB12_odBoxOk 17 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_11 :
    lm6HiB12_odBoxOk 17 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_12 :
    lm6HiB12_odBoxOk 17 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_13 :
    lm6HiB12_odBoxOk 17 ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_14 :
    lm6HiB12_odBoxOk 17 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od17_15 :
    lm6HiB12_odBoxOk 17 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 17
      40 1 18 1 lm6HiB12_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od17_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB12_od18_0 :
    lm6HiB12_odBoxOk 18 ⟨38, 39, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_1 :
    lm6HiB12_odBoxOk 18 ⟨78, 79, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_2 :
    lm6HiB12_odBoxOk 18 ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_3 :
    lm6HiB12_odBoxOk 18 ⟨81, 83, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_4 :
    lm6HiB12_odBoxOk 18 ⟨83, 87, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_5 :
    lm6HiB12_odBoxOk 18 ⟨87, 91, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_6 :
    lm6HiB12_odBoxOk 18 ⟨91, 95, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_7 :
    lm6HiB12_odBoxOk 18 ⟨95, 103, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_8 :
    lm6HiB12_odBoxOk 18 ⟨103, 111, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_9 :
    lm6HiB12_odBoxOk 18 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_10 :
    lm6HiB12_odBoxOk 18 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_11 :
    lm6HiB12_odBoxOk 18 ⟨127, 143, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_12 :
    lm6HiB12_odBoxOk 18 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB12_od18_13 :
    lm6HiB12_odBoxOk 18 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB12_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB12_pPos lm6HiB12_pNeg
      lm6HiB12_pPosCol lm6HiB12_pNegCol 1029 1034 2250 2325 2000 18
      40 1 19 1 lm6HiB12_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB12_od18_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
