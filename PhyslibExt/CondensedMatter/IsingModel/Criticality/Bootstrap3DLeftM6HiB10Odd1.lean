/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5145, 0.5170] x [1.05000, 1.08750]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..10]` for `lm6HiB10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB10_od5_0 :
    lm6HiB10_odBoxOk 5 ⟨24, 25, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_1 :
    lm6HiB10_odBoxOk 5 ⟨25, 26, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_2 :
    lm6HiB10_odBoxOk 5 ⟨52, 53, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_3 :
    lm6HiB10_odBoxOk 5 ⟨106, 107, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_4 :
    lm6HiB10_odBoxOk 5 ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_5 :
    lm6HiB10_odBoxOk 5 ⟨108, 109, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_6 :
    lm6HiB10_odBoxOk 5 ⟨109, 110, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_7 :
    lm6HiB10_odBoxOk 5 ⟨110, 111, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_8 :
    lm6HiB10_odBoxOk 5 ⟨111, 113, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_9 :
    lm6HiB10_odBoxOk 5 ⟨113, 115, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_10 :
    lm6HiB10_odBoxOk 5 ⟨115, 119, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_11 :
    lm6HiB10_odBoxOk 5 ⟨119, 123, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_12 :
    lm6HiB10_odBoxOk 5 ⟨123, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_13 :
    lm6HiB10_odBoxOk 5 ⟨131, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_14 :
    lm6HiB10_odBoxOk 5 ⟨139, 147, 16, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_15 :
    lm6HiB10_odBoxOk 5 ⟨147, 163, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_16 :
    lm6HiB10_odBoxOk 5 ⟨163, 179, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_17 :
    lm6HiB10_odBoxOk 5 ⟨179, 195, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_18 :
    lm6HiB10_odBoxOk 5 ⟨195, 211, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_19 :
    lm6HiB10_odBoxOk 5 ⟨211, 243, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_20 :
    lm6HiB10_odBoxOk 5 ⟨243, 275, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_21 :
    lm6HiB10_odBoxOk 5 ⟨275, 307, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_22 :
    lm6HiB10_odBoxOk 5 ⟨307, 339, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_23 :
    lm6HiB10_odBoxOk 5 ⟨339, 371, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_24 :
    lm6HiB10_odBoxOk 5 ⟨371, 403, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_25 :
    lm6HiB10_odBoxOk 5 ⟨403, 467, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_26 :
    lm6HiB10_odBoxOk 5 ⟨467, 531, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_27 :
    lm6HiB10_odBoxOk 5 ⟨531, 595, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od5_28 :
    lm6HiB10_odBoxOk 5 ⟨595, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 5
      40 1 6 1 lm6HiB10_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od5_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB10_od6_0 :
    lm6HiB10_odBoxOk 6 ⟨28, 29, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_1 :
    lm6HiB10_odBoxOk 6 ⟨29, 31, 4, 33, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_2 :
    lm6HiB10_odBoxOk 6 ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_3 :
    lm6HiB10_odBoxOk 6 ⟨33, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_4 :
    lm6HiB10_odBoxOk 6 ⟨35, 37, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_5 :
    lm6HiB10_odBoxOk 6 ⟨37, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_6 :
    lm6HiB10_odBoxOk 6 ⟨41, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_7 :
    lm6HiB10_odBoxOk 6 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_8 :
    lm6HiB10_odBoxOk 6 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_9 :
    lm6HiB10_odBoxOk 6 ⟨53, 61, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_10 :
    lm6HiB10_odBoxOk 6 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_11 :
    lm6HiB10_odBoxOk 6 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_12 :
    lm6HiB10_odBoxOk 6 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_13 :
    lm6HiB10_odBoxOk 6 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_14 :
    lm6HiB10_odBoxOk 6 ⟨93, 109, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_15 :
    lm6HiB10_odBoxOk 6 ⟨109, 125, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_16 :
    lm6HiB10_odBoxOk 6 ⟨125, 141, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_17 :
    lm6HiB10_odBoxOk 6 ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od6_18 :
    lm6HiB10_odBoxOk 6 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 6
      40 1 7 1 lm6HiB10_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od6_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB10_od7_0 :
    lm6HiB10_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_1 :
    lm6HiB10_odBoxOk 7 ⟨33, 34, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_2 :
    lm6HiB10_odBoxOk 7 ⟨68, 69, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_3 :
    lm6HiB10_odBoxOk 7 ⟨138, 139, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_4 :
    lm6HiB10_odBoxOk 7 ⟨139, 140, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_5 :
    lm6HiB10_odBoxOk 7 ⟨70, 71, 8, 32, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_6 :
    lm6HiB10_odBoxOk 7 ⟨71, 72, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_7 :
    lm6HiB10_odBoxOk 7 ⟨72, 73, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_8 :
    lm6HiB10_odBoxOk 7 ⟨73, 75, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_9 :
    lm6HiB10_odBoxOk 7 ⟨75, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_10 :
    lm6HiB10_odBoxOk 7 ⟨77, 81, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_11 :
    lm6HiB10_odBoxOk 7 ⟨81, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_12 :
    lm6HiB10_odBoxOk 7 ⟨85, 89, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_13 :
    lm6HiB10_odBoxOk 7 ⟨89, 97, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_14 :
    lm6HiB10_odBoxOk 7 ⟨97, 105, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_15 :
    lm6HiB10_odBoxOk 7 ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_16 :
    lm6HiB10_odBoxOk 7 ⟨113, 121, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_17 :
    lm6HiB10_odBoxOk 7 ⟨121, 137, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_18 :
    lm6HiB10_odBoxOk 7 ⟨137, 153, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_19 :
    lm6HiB10_odBoxOk 7 ⟨153, 169, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_20 :
    lm6HiB10_odBoxOk 7 ⟨169, 185, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_21 :
    lm6HiB10_odBoxOk 7 ⟨185, 201, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_22 :
    lm6HiB10_odBoxOk 7 ⟨201, 233, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_23 :
    lm6HiB10_odBoxOk 7 ⟨233, 265, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_24 :
    lm6HiB10_odBoxOk 7 ⟨265, 297, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od7_25 :
    lm6HiB10_odBoxOk 7 ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 7
      40 1 8 1 lm6HiB10_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od7_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB10_od8_0 :
    lm6HiB10_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_1 :
    lm6HiB10_odBoxOk 8 ⟨37, 39, 4, 31, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_2 :
    lm6HiB10_odBoxOk 8 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_3 :
    lm6HiB10_odBoxOk 8 ⟨41, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_4 :
    lm6HiB10_odBoxOk 8 ⟨43, 45, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_5 :
    lm6HiB10_odBoxOk 8 ⟨45, 49, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_6 :
    lm6HiB10_odBoxOk 8 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_7 :
    lm6HiB10_odBoxOk 8 ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_8 :
    lm6HiB10_odBoxOk 8 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_9 :
    lm6HiB10_odBoxOk 8 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_10 :
    lm6HiB10_odBoxOk 8 ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_11 :
    lm6HiB10_odBoxOk 8 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_12 :
    lm6HiB10_odBoxOk 8 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_13 :
    lm6HiB10_odBoxOk 8 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_14 :
    lm6HiB10_odBoxOk 8 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_15 :
    lm6HiB10_odBoxOk 8 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_16 :
    lm6HiB10_odBoxOk 8 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od8_17 :
    lm6HiB10_odBoxOk 8 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 8
      40 1 9 1 lm6HiB10_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB10_od9_0 :
    lm6HiB10_odBoxOk 9 ⟨40, 41, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_1 :
    lm6HiB10_odBoxOk 9 ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_2 :
    lm6HiB10_odBoxOk 9 ⟨84, 85, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_3 :
    lm6HiB10_odBoxOk 9 ⟨85, 86, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_4 :
    lm6HiB10_odBoxOk 9 ⟨86, 87, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_5 :
    lm6HiB10_odBoxOk 9 ⟨87, 89, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_6 :
    lm6HiB10_odBoxOk 9 ⟨89, 91, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_7 :
    lm6HiB10_odBoxOk 9 ⟨91, 93, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_8 :
    lm6HiB10_odBoxOk 9 ⟨93, 97, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_9 :
    lm6HiB10_odBoxOk 9 ⟨97, 101, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_10 :
    lm6HiB10_odBoxOk 9 ⟨101, 109, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_11 :
    lm6HiB10_odBoxOk 9 ⟨109, 117, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_12 :
    lm6HiB10_odBoxOk 9 ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_13 :
    lm6HiB10_odBoxOk 9 ⟨125, 133, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_14 :
    lm6HiB10_odBoxOk 9 ⟨133, 149, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_15 :
    lm6HiB10_odBoxOk 9 ⟨149, 165, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_16 :
    lm6HiB10_odBoxOk 9 ⟨165, 181, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_17 :
    lm6HiB10_odBoxOk 9 ⟨181, 197, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_18 :
    lm6HiB10_odBoxOk 9 ⟨197, 213, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_19 :
    lm6HiB10_odBoxOk 9 ⟨213, 245, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_20 :
    lm6HiB10_odBoxOk 9 ⟨245, 277, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_21 :
    lm6HiB10_odBoxOk 9 ⟨277, 309, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od9_22 :
    lm6HiB10_odBoxOk 9 ⟨309, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 9
      40 1 10 1 lm6HiB10_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiB10_od10_0 :
    lm6HiB10_odBoxOk 10 ⟨44, 45, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_1 :
    lm6HiB10_odBoxOk 10 ⟨45, 47, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_2 :
    lm6HiB10_odBoxOk 10 ⟨47, 49, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_3 :
    lm6HiB10_odBoxOk 10 ⟨49, 51, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_4 :
    lm6HiB10_odBoxOk 10 ⟨51, 53, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_5 :
    lm6HiB10_odBoxOk 10 ⟨53, 57, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_6 :
    lm6HiB10_odBoxOk 10 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_7 :
    lm6HiB10_odBoxOk 10 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_8 :
    lm6HiB10_odBoxOk 10 ⟨65, 73, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_9 :
    lm6HiB10_odBoxOk 10 ⟨73, 81, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_10 :
    lm6HiB10_odBoxOk 10 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_11 :
    lm6HiB10_odBoxOk 10 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_12 :
    lm6HiB10_odBoxOk 10 ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_13 :
    lm6HiB10_odBoxOk 10 ⟨105, 121, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_14 :
    lm6HiB10_odBoxOk 10 ⟨121, 137, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_15 :
    lm6HiB10_odBoxOk 10 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiB10_od10_16 :
    lm6HiB10_odBoxOk 10 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiB10_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB10_pPos lm6HiB10_pNeg
      lm6HiB10_pPosCol lm6HiB10_pNegCol 1029 1034 2100 2175 2000 10
      40 1 11 1 lm6HiB10_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiB10_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
