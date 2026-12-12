/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10aCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5090, 0.5120] x [1.0250, 1.0562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..13]` for `lm3HiB10a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB10a_od5_0 :
    lm3HiB10a_odBoxOk 5 ⟨24, 25, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_1 :
    lm3HiB10a_odBoxOk 5 ⟨25, 26, 4, 26, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_2 :
    lm3HiB10a_odBoxOk 5 ⟨52, 53, 8, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_3 :
    lm3HiB10a_odBoxOk 5 ⟨106, 107, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_4 :
    lm3HiB10a_odBoxOk 5 ⟨107, 108, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_5 :
    lm3HiB10a_odBoxOk 5 ⟨108, 109, 16, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_6 :
    lm3HiB10a_odBoxOk 5 ⟨109, 111, 16, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_7 :
    lm3HiB10a_odBoxOk 5 ⟨111, 113, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_8 :
    lm3HiB10a_odBoxOk 5 ⟨113, 117, 16, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_9 :
    lm3HiB10a_odBoxOk 5 ⟨117, 121, 16, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_10 :
    lm3HiB10a_odBoxOk 5 ⟨121, 129, 16, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_11 :
    lm3HiB10a_odBoxOk 5 ⟨129, 137, 16, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_12 :
    lm3HiB10a_odBoxOk 5 ⟨137, 145, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_13 :
    lm3HiB10a_odBoxOk 5 ⟨145, 161, 16, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_14 :
    lm3HiB10a_odBoxOk 5 ⟨161, 177, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_15 :
    lm3HiB10a_odBoxOk 5 ⟨177, 193, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_16 :
    lm3HiB10a_odBoxOk 5 ⟨193, 209, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_17 :
    lm3HiB10a_odBoxOk 5 ⟨209, 241, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_18 :
    lm3HiB10a_odBoxOk 5 ⟨241, 273, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_19 :
    lm3HiB10a_odBoxOk 5 ⟨273, 305, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_20 :
    lm3HiB10a_odBoxOk 5 ⟨305, 337, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_21 :
    lm3HiB10a_odBoxOk 5 ⟨337, 369, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_22 :
    lm3HiB10a_odBoxOk 5 ⟨369, 433, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_23 :
    lm3HiB10a_odBoxOk 5 ⟨433, 497, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od5_24 :
    lm3HiB10a_odBoxOk 5 ⟨497, 512, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 5
      32 1 6 1 lm3HiB10a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od6_0 :
    lm3HiB10a_odBoxOk 6 ⟨28, 29, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_1 :
    lm3HiB10a_odBoxOk 6 ⟨29, 31, 4, 25, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_2 :
    lm3HiB10a_odBoxOk 6 ⟨31, 33, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_3 :
    lm3HiB10a_odBoxOk 6 ⟨33, 35, 4, 24, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_4 :
    lm3HiB10a_odBoxOk 6 ⟨35, 37, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_5 :
    lm3HiB10a_odBoxOk 6 ⟨37, 41, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_6 :
    lm3HiB10a_odBoxOk 6 ⟨41, 45, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_7 :
    lm3HiB10a_odBoxOk 6 ⟨45, 49, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_8 :
    lm3HiB10a_odBoxOk 6 ⟨49, 53, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_9 :
    lm3HiB10a_odBoxOk 6 ⟨53, 61, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_10 :
    lm3HiB10a_odBoxOk 6 ⟨61, 69, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_11 :
    lm3HiB10a_odBoxOk 6 ⟨69, 77, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_12 :
    lm3HiB10a_odBoxOk 6 ⟨77, 85, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_13 :
    lm3HiB10a_odBoxOk 6 ⟨85, 93, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_14 :
    lm3HiB10a_odBoxOk 6 ⟨93, 109, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_15 :
    lm3HiB10a_odBoxOk 6 ⟨109, 125, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od6_16 :
    lm3HiB10a_odBoxOk 6 ⟨125, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 6
      32 1 7 1 lm3HiB10a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od6_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od7_0 :
    lm3HiB10a_odBoxOk 7 ⟨32, 33, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_1 :
    lm3HiB10a_odBoxOk 7 ⟨33, 34, 4, 24, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_2 :
    lm3HiB10a_odBoxOk 7 ⟨68, 69, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_3 :
    lm3HiB10a_odBoxOk 7 ⟨69, 70, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_4 :
    lm3HiB10a_odBoxOk 7 ⟨35, 36, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_5 :
    lm3HiB10a_odBoxOk 7 ⟨36, 37, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_6 :
    lm3HiB10a_odBoxOk 7 ⟨37, 38, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_7 :
    lm3HiB10a_odBoxOk 7 ⟨19, 20, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_8 :
    lm3HiB10a_odBoxOk 7 ⟨20, 21, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_9 :
    lm3HiB10a_odBoxOk 7 ⟨21, 23, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_10 :
    lm3HiB10a_odBoxOk 7 ⟨23, 25, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_11 :
    lm3HiB10a_odBoxOk 7 ⟨25, 27, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_12 :
    lm3HiB10a_odBoxOk 7 ⟨27, 29, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_13 :
    lm3HiB10a_odBoxOk 7 ⟨29, 33, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_14 :
    lm3HiB10a_odBoxOk 7 ⟨33, 37, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_15 :
    lm3HiB10a_odBoxOk 7 ⟨37, 41, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_16 :
    lm3HiB10a_odBoxOk 7 ⟨41, 45, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_17 :
    lm3HiB10a_odBoxOk 7 ⟨45, 49, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_18 :
    lm3HiB10a_odBoxOk 7 ⟨49, 57, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od7_19 :
    lm3HiB10a_odBoxOk 7 ⟨57, 64, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 7
      32 1 8 1 lm3HiB10a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od7_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od8_0 :
    lm3HiB10a_odBoxOk 8 ⟨18, 19, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_1 :
    lm3HiB10a_odBoxOk 8 ⟨38, 39, 4, 23, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_2 :
    lm3HiB10a_odBoxOk 8 ⟨39, 41, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_3 :
    lm3HiB10a_odBoxOk 8 ⟨41, 43, 4, 22, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_4 :
    lm3HiB10a_odBoxOk 8 ⟨43, 45, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_5 :
    lm3HiB10a_odBoxOk 8 ⟨45, 49, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_6 :
    lm3HiB10a_odBoxOk 8 ⟨49, 53, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_7 :
    lm3HiB10a_odBoxOk 8 ⟨53, 57, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_8 :
    lm3HiB10a_odBoxOk 8 ⟨57, 61, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_9 :
    lm3HiB10a_odBoxOk 8 ⟨61, 69, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_10 :
    lm3HiB10a_odBoxOk 8 ⟨69, 77, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_11 :
    lm3HiB10a_odBoxOk 8 ⟨77, 85, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_12 :
    lm3HiB10a_odBoxOk 8 ⟨85, 93, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_13 :
    lm3HiB10a_odBoxOk 8 ⟨93, 101, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_14 :
    lm3HiB10a_odBoxOk 8 ⟨101, 117, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od8_15 :
    lm3HiB10a_odBoxOk 8 ⟨117, 128, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 8
      32 1 9 1 lm3HiB10a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od9_0 :
    lm3HiB10a_odBoxOk 9 ⟨40, 41, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_1 :
    lm3HiB10a_odBoxOk 9 ⟨41, 42, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_2 :
    lm3HiB10a_odBoxOk 9 ⟨42, 43, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_3 :
    lm3HiB10a_odBoxOk 9 ⟨43, 44, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_4 :
    lm3HiB10a_odBoxOk 9 ⟨44, 45, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_5 :
    lm3HiB10a_odBoxOk 9 ⟨45, 47, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_6 :
    lm3HiB10a_odBoxOk 9 ⟨47, 49, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_7 :
    lm3HiB10a_odBoxOk 9 ⟨49, 51, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_8 :
    lm3HiB10a_odBoxOk 9 ⟨51, 55, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_9 :
    lm3HiB10a_odBoxOk 9 ⟨55, 59, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_10 :
    lm3HiB10a_odBoxOk 9 ⟨59, 63, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_11 :
    lm3HiB10a_odBoxOk 9 ⟨63, 71, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_12 :
    lm3HiB10a_odBoxOk 9 ⟨71, 79, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_13 :
    lm3HiB10a_odBoxOk 9 ⟨79, 87, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_14 :
    lm3HiB10a_odBoxOk 9 ⟨87, 95, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_15 :
    lm3HiB10a_odBoxOk 9 ⟨95, 111, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_16 :
    lm3HiB10a_odBoxOk 9 ⟨111, 127, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od9_17 :
    lm3HiB10a_odBoxOk 9 ⟨127, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 9
      32 1 10 1 lm3HiB10a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od10_0 :
    lm3HiB10a_odBoxOk 10 ⟨22, 23, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_1 :
    lm3HiB10a_odBoxOk 10 ⟨46, 47, 4, 21, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_2 :
    lm3HiB10a_odBoxOk 10 ⟨47, 49, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_3 :
    lm3HiB10a_odBoxOk 10 ⟨49, 51, 4, 20, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_4 :
    lm3HiB10a_odBoxOk 10 ⟨51, 55, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_5 :
    lm3HiB10a_odBoxOk 10 ⟨55, 59, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_6 :
    lm3HiB10a_odBoxOk 10 ⟨59, 63, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_7 :
    lm3HiB10a_odBoxOk 10 ⟨63, 67, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_8 :
    lm3HiB10a_odBoxOk 10 ⟨67, 75, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_9 :
    lm3HiB10a_odBoxOk 10 ⟨75, 83, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_10 :
    lm3HiB10a_odBoxOk 10 ⟨83, 91, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_11 :
    lm3HiB10a_odBoxOk 10 ⟨91, 99, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_12 :
    lm3HiB10a_odBoxOk 10 ⟨99, 115, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od10_13 :
    lm3HiB10a_odBoxOk 10 ⟨115, 128, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 10
      32 1 11 1 lm3HiB10a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od10_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od11_0 :
    lm3HiB10a_odBoxOk 11 ⟨48, 49, 4, 20, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_1 :
    lm3HiB10a_odBoxOk 11 ⟨49, 51, 4, 20, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_2 :
    lm3HiB10a_odBoxOk 11 ⟨51, 52, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_3 :
    lm3HiB10a_odBoxOk 11 ⟨26, 27, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_4 :
    lm3HiB10a_odBoxOk 11 ⟨27, 28, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_5 :
    lm3HiB10a_odBoxOk 11 ⟨28, 29, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_6 :
    lm3HiB10a_odBoxOk 11 ⟨29, 31, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_7 :
    lm3HiB10a_odBoxOk 11 ⟨31, 33, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_8 :
    lm3HiB10a_odBoxOk 11 ⟨33, 35, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_9 :
    lm3HiB10a_odBoxOk 11 ⟨35, 39, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_10 :
    lm3HiB10a_odBoxOk 11 ⟨39, 43, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_11 :
    lm3HiB10a_odBoxOk 11 ⟨43, 47, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_12 :
    lm3HiB10a_odBoxOk 11 ⟨47, 51, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_13 :
    lm3HiB10a_odBoxOk 11 ⟨51, 59, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od11_14 :
    lm3HiB10a_odBoxOk 11 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 11
      32 1 12 1 lm3HiB10a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od11_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od12_0 :
    lm3HiB10a_odBoxOk 12 ⟨26, 27, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_1 :
    lm3HiB10a_odBoxOk 12 ⟨27, 28, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_2 :
    lm3HiB10a_odBoxOk 12 ⟨28, 29, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_3 :
    lm3HiB10a_odBoxOk 12 ⟨29, 31, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_4 :
    lm3HiB10a_odBoxOk 12 ⟨31, 33, 2, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_5 :
    lm3HiB10a_odBoxOk 12 ⟨33, 35, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_6 :
    lm3HiB10a_odBoxOk 12 ⟨35, 37, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_7 :
    lm3HiB10a_odBoxOk 12 ⟨37, 41, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_8 :
    lm3HiB10a_odBoxOk 12 ⟨41, 45, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_9 :
    lm3HiB10a_odBoxOk 12 ⟨45, 49, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_10 :
    lm3HiB10a_odBoxOk 12 ⟨49, 53, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_11 :
    lm3HiB10a_odBoxOk 12 ⟨53, 61, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od12_12 :
    lm3HiB10a_odBoxOk 12 ⟨61, 64, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 12
      32 1 13 1 lm3HiB10a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od12_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od13_0 :
    lm3HiB10a_odBoxOk 13 ⟨56, 57, 4, 18, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_1 :
    lm3HiB10a_odBoxOk 13 ⟨57, 59, 4, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_2 :
    lm3HiB10a_odBoxOk 13 ⟨59, 61, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_3 :
    lm3HiB10a_odBoxOk 13 ⟨61, 63, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_4 :
    lm3HiB10a_odBoxOk 13 ⟨63, 65, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_5 :
    lm3HiB10a_odBoxOk 13 ⟨65, 69, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_6 :
    lm3HiB10a_odBoxOk 13 ⟨69, 73, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_7 :
    lm3HiB10a_odBoxOk 13 ⟨73, 77, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_8 :
    lm3HiB10a_odBoxOk 13 ⟨77, 85, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_9 :
    lm3HiB10a_odBoxOk 13 ⟨85, 93, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_10 :
    lm3HiB10a_odBoxOk 13 ⟨93, 101, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_11 :
    lm3HiB10a_odBoxOk 13 ⟨101, 109, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_12 :
    lm3HiB10a_odBoxOk 13 ⟨109, 125, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od13_13 :
    lm3HiB10a_odBoxOk 13 ⟨125, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 13
      32 1 14 1 lm3HiB10a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od13_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
