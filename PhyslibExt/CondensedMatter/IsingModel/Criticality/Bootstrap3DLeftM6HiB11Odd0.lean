/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB11Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [1.08750, 1.12500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..4]` for `lm6HiB11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB11_od0_0 :
    lm6HiB11_odBoxOk 0 ⟨24, 25, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_1 :
    lm6HiB11_odBoxOk 0 ⟨25, 27, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_2 :
    lm6HiB11_odBoxOk 0 ⟨27, 29, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_3 :
    lm6HiB11_odBoxOk 0 ⟨29, 31, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_4 :
    lm6HiB11_odBoxOk 0 ⟨31, 35, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_5 :
    lm6HiB11_odBoxOk 0 ⟨35, 39, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_6 :
    lm6HiB11_odBoxOk 0 ⟨39, 43, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_7 :
    lm6HiB11_odBoxOk 0 ⟨43, 47, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_8 :
    lm6HiB11_odBoxOk 0 ⟨47, 55, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_9 :
    lm6HiB11_odBoxOk 0 ⟨55, 63, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_10 :
    lm6HiB11_odBoxOk 0 ⟨63, 71, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_11 :
    lm6HiB11_odBoxOk 0 ⟨71, 79, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_12 :
    lm6HiB11_odBoxOk 0 ⟨79, 87, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_13 :
    lm6HiB11_odBoxOk 0 ⟨87, 103, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_14 :
    lm6HiB11_odBoxOk 0 ⟨103, 119, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_15 :
    lm6HiB11_odBoxOk 0 ⟨119, 135, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_16 :
    lm6HiB11_odBoxOk 0 ⟨135, 151, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_17 :
    lm6HiB11_odBoxOk 0 ⟨151, 167, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_18 :
    lm6HiB11_odBoxOk 0 ⟨167, 183, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_19 :
    lm6HiB11_odBoxOk 0 ⟨183, 215, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_20 :
    lm6HiB11_odBoxOk 0 ⟨215, 247, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_21 :
    lm6HiB11_odBoxOk 0 ⟨247, 279, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_22 :
    lm6HiB11_odBoxOk 0 ⟨279, 311, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od0_23 :
    lm6HiB11_odBoxOk 0 ⟨311, 320, 8, 2, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 0
      40 1 3 1 lm6HiB11_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od1_0 :
    lm6HiB11_odBoxOk 1 ⟨16, 17, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_1 :
    lm6HiB11_odBoxOk 1 ⟨17, 18, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_2 :
    lm6HiB11_odBoxOk 1 ⟨18, 19, 8, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_3 :
    lm6HiB11_odBoxOk 1 ⟨19, 21, 8, 38, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_4 :
    lm6HiB11_odBoxOk 1 ⟨21, 22, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_5 :
    lm6HiB11_odBoxOk 1 ⟨22, 23, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_6 :
    lm6HiB11_odBoxOk 1 ⟨23, 25, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_7 :
    lm6HiB11_odBoxOk 1 ⟨25, 27, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_8 :
    lm6HiB11_odBoxOk 1 ⟨27, 29, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_9 :
    lm6HiB11_odBoxOk 1 ⟨29, 31, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_10 :
    lm6HiB11_odBoxOk 1 ⟨31, 33, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_11 :
    lm6HiB11_odBoxOk 1 ⟨33, 35, 8, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_12 :
    lm6HiB11_odBoxOk 1 ⟨35, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_13 :
    lm6HiB11_odBoxOk 1 ⟨39, 43, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_14 :
    lm6HiB11_odBoxOk 1 ⟨43, 47, 8, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_15 :
    lm6HiB11_odBoxOk 1 ⟨47, 51, 8, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_16 :
    lm6HiB11_odBoxOk 1 ⟨51, 55, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_17 :
    lm6HiB11_odBoxOk 1 ⟨55, 63, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_18 :
    lm6HiB11_odBoxOk 1 ⟨63, 71, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_19 :
    lm6HiB11_odBoxOk 1 ⟨71, 79, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_20 :
    lm6HiB11_odBoxOk 1 ⟨79, 87, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_21 :
    lm6HiB11_odBoxOk 1 ⟨87, 95, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_22 :
    lm6HiB11_odBoxOk 1 ⟨95, 111, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_23 :
    lm6HiB11_odBoxOk 1 ⟨111, 127, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_24 :
    lm6HiB11_odBoxOk 1 ⟨127, 143, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_25 :
    lm6HiB11_odBoxOk 1 ⟨143, 159, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_26 :
    lm6HiB11_odBoxOk 1 ⟨159, 175, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_27 :
    lm6HiB11_odBoxOk 1 ⟨175, 191, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_28 :
    lm6HiB11_odBoxOk 1 ⟨191, 223, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_29 :
    lm6HiB11_odBoxOk 1 ⟨223, 255, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_30 :
    lm6HiB11_odBoxOk 1 ⟨255, 287, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_31 :
    lm6HiB11_odBoxOk 1 ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od1_32 :
    lm6HiB11_odBoxOk 1 ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 1
      40 1 2 1 lm6HiB11_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od2_0 :
    lm6HiB11_odBoxOk 2 ⟨24, 25, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_1 :
    lm6HiB11_odBoxOk 2 ⟨25, 26, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_2 :
    lm6HiB11_odBoxOk 2 ⟨52, 53, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_3 :
    lm6HiB11_odBoxOk 2 ⟨53, 54, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_4 :
    lm6HiB11_odBoxOk 2 ⟨27, 28, 8, 37, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_5 :
    lm6HiB11_odBoxOk 2 ⟨56, 57, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_6 :
    lm6HiB11_odBoxOk 2 ⟨57, 59, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_7 :
    lm6HiB11_odBoxOk 2 ⟨59, 61, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_8 :
    lm6HiB11_odBoxOk 2 ⟨61, 63, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_9 :
    lm6HiB11_odBoxOk 2 ⟨63, 67, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_10 :
    lm6HiB11_odBoxOk 2 ⟨67, 71, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_11 :
    lm6HiB11_odBoxOk 2 ⟨71, 75, 16, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_12 :
    lm6HiB11_odBoxOk 2 ⟨75, 83, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_13 :
    lm6HiB11_odBoxOk 2 ⟨83, 91, 16, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_14 :
    lm6HiB11_odBoxOk 2 ⟨91, 99, 16, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_15 :
    lm6HiB11_odBoxOk 2 ⟨99, 107, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_16 :
    lm6HiB11_odBoxOk 2 ⟨107, 123, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_17 :
    lm6HiB11_odBoxOk 2 ⟨123, 139, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_18 :
    lm6HiB11_odBoxOk 2 ⟨139, 155, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_19 :
    lm6HiB11_odBoxOk 2 ⟨155, 171, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_20 :
    lm6HiB11_odBoxOk 2 ⟨171, 187, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_21 :
    lm6HiB11_odBoxOk 2 ⟨187, 219, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_22 :
    lm6HiB11_odBoxOk 2 ⟨219, 251, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_23 :
    lm6HiB11_odBoxOk 2 ⟨251, 283, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_24 :
    lm6HiB11_odBoxOk 2 ⟨283, 315, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_25 :
    lm6HiB11_odBoxOk 2 ⟨315, 347, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_26 :
    lm6HiB11_odBoxOk 2 ⟨347, 411, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_27 :
    lm6HiB11_odBoxOk 2 ⟨411, 475, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_28 :
    lm6HiB11_odBoxOk 2 ⟨475, 539, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_29 :
    lm6HiB11_odBoxOk 2 ⟨539, 603, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od2_30 :
    lm6HiB11_odBoxOk 2 ⟨603, 640, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 2
      40 1 3 1 lm6HiB11_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od3_0 :
    lm6HiB11_odBoxOk 3 ⟨16, 17, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_1 :
    lm6HiB11_odBoxOk 3 ⟨17, 18, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_2 :
    lm6HiB11_odBoxOk 3 ⟨36, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_3 :
    lm6HiB11_odBoxOk 3 ⟨37, 38, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_4 :
    lm6HiB11_odBoxOk 3 ⟨38, 39, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_5 :
    lm6HiB11_odBoxOk 3 ⟨39, 41, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_6 :
    lm6HiB11_odBoxOk 3 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_7 :
    lm6HiB11_odBoxOk 3 ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_8 :
    lm6HiB11_odBoxOk 3 ⟨45, 47, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_9 :
    lm6HiB11_odBoxOk 3 ⟨47, 51, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_10 :
    lm6HiB11_odBoxOk 3 ⟨51, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_11 :
    lm6HiB11_odBoxOk 3 ⟨55, 59, 8, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_12 :
    lm6HiB11_odBoxOk 3 ⟨59, 63, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_13 :
    lm6HiB11_odBoxOk 3 ⟨63, 71, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_14 :
    lm6HiB11_odBoxOk 3 ⟨71, 79, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_15 :
    lm6HiB11_odBoxOk 3 ⟨79, 87, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_16 :
    lm6HiB11_odBoxOk 3 ⟨87, 95, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_17 :
    lm6HiB11_odBoxOk 3 ⟨95, 103, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_18 :
    lm6HiB11_odBoxOk 3 ⟨103, 119, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_19 :
    lm6HiB11_odBoxOk 3 ⟨119, 135, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_20 :
    lm6HiB11_odBoxOk 3 ⟨135, 151, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_21 :
    lm6HiB11_odBoxOk 3 ⟨151, 167, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_22 :
    lm6HiB11_odBoxOk 3 ⟨167, 183, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_23 :
    lm6HiB11_odBoxOk 3 ⟨183, 215, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_24 :
    lm6HiB11_odBoxOk 3 ⟨215, 247, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_25 :
    lm6HiB11_odBoxOk 3 ⟨247, 279, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_26 :
    lm6HiB11_odBoxOk 3 ⟨279, 311, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od3_27 :
    lm6HiB11_odBoxOk 3 ⟨311, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 3
      40 1 4 1 lm6HiB11_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od3_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB11_od4_0 :
    lm6HiB11_odBoxOk 4 ⟨20, 21, 4, 35, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_1 :
    lm6HiB11_odBoxOk 4 ⟨21, 22, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_2 :
    lm6HiB11_odBoxOk 4 ⟨22, 23, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_3 :
    lm6HiB11_odBoxOk 4 ⟨23, 24, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_4 :
    lm6HiB11_odBoxOk 4 ⟨12, 13, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_5 :
    lm6HiB11_odBoxOk 4 ⟨13, 14, 2, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_6 :
    lm6HiB11_odBoxOk 4 ⟨14, 15, 2, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_7 :
    lm6HiB11_odBoxOk 4 ⟨15, 16, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_8 :
    lm6HiB11_odBoxOk 4 ⟨8, 9, 1, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_9 :
    lm6HiB11_odBoxOk 4 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_10 :
    lm6HiB11_odBoxOk 4 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_11 :
    lm6HiB11_odBoxOk 4 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_12 :
    lm6HiB11_odBoxOk 4 ⟨12, 14, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_13 :
    lm6HiB11_odBoxOk 4 ⟨14, 16, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_14 :
    lm6HiB11_odBoxOk 4 ⟨16, 18, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_15 :
    lm6HiB11_odBoxOk 4 ⟨18, 20, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_16 :
    lm6HiB11_odBoxOk 4 ⟨20, 22, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_17 :
    lm6HiB11_odBoxOk 4 ⟨22, 26, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_18 :
    lm6HiB11_odBoxOk 4 ⟨26, 30, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_19 :
    lm6HiB11_odBoxOk 4 ⟨30, 34, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_20 :
    lm6HiB11_odBoxOk 4 ⟨34, 38, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB11_od4_21 :
    lm6HiB11_odBoxOk 4 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB11_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_pPos lm6HiB11_pNeg
      lm6HiB11_pPosCol lm6HiB11_pNegCol 1029 1034 2175 2250 2000 4
      40 1 5 1 lm6HiB11_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_od4_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
