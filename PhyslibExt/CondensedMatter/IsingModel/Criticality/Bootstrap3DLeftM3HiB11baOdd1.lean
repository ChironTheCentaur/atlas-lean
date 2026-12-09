/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5090, 0.5120] x [1.11875, 1.134375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..17]` for `lm3HiB11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11ba_od6_0 :
    lm3HiB11ba_odBoxOk 6 ⟨28, 29, 4, 25, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_1 :
    lm3HiB11ba_odBoxOk 6 ⟨29, 31, 4, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_2 :
    lm3HiB11ba_odBoxOk 6 ⟨31, 33, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_3 :
    lm3HiB11ba_odBoxOk 6 ⟨33, 35, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_4 :
    lm3HiB11ba_odBoxOk 6 ⟨35, 37, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_5 :
    lm3HiB11ba_odBoxOk 6 ⟨37, 41, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_6 :
    lm3HiB11ba_odBoxOk 6 ⟨41, 45, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_7 :
    lm3HiB11ba_odBoxOk 6 ⟨45, 49, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_8 :
    lm3HiB11ba_odBoxOk 6 ⟨49, 53, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_9 :
    lm3HiB11ba_odBoxOk 6 ⟨53, 61, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_10 :
    lm3HiB11ba_odBoxOk 6 ⟨61, 69, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_11 :
    lm3HiB11ba_odBoxOk 6 ⟨69, 77, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_12 :
    lm3HiB11ba_odBoxOk 6 ⟨77, 85, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_13 :
    lm3HiB11ba_odBoxOk 6 ⟨85, 93, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_14 :
    lm3HiB11ba_odBoxOk 6 ⟨93, 109, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_15 :
    lm3HiB11ba_odBoxOk 6 ⟨109, 125, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od6_16 :
    lm3HiB11ba_odBoxOk 6 ⟨125, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 6
      32 1 7 1 lm3HiB11ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od6_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od7_0 :
    lm3HiB11ba_odBoxOk 7 ⟨32, 33, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_1 :
    lm3HiB11ba_odBoxOk 7 ⟨33, 34, 4, 24, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_2 :
    lm3HiB11ba_odBoxOk 7 ⟨68, 69, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_3 :
    lm3HiB11ba_odBoxOk 7 ⟨69, 70, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_4 :
    lm3HiB11ba_odBoxOk 7 ⟨35, 36, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_5 :
    lm3HiB11ba_odBoxOk 7 ⟨36, 37, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_6 :
    lm3HiB11ba_odBoxOk 7 ⟨37, 38, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_7 :
    lm3HiB11ba_odBoxOk 7 ⟨19, 20, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_8 :
    lm3HiB11ba_odBoxOk 7 ⟨20, 21, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_9 :
    lm3HiB11ba_odBoxOk 7 ⟨21, 22, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_10 :
    lm3HiB11ba_odBoxOk 7 ⟨11, 12, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_11 :
    lm3HiB11ba_odBoxOk 7 ⟨12, 13, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_12 :
    lm3HiB11ba_odBoxOk 7 ⟨13, 14, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_13 :
    lm3HiB11ba_odBoxOk 7 ⟨14, 16, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_14 :
    lm3HiB11ba_odBoxOk 7 ⟨16, 18, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_15 :
    lm3HiB11ba_odBoxOk 7 ⟨18, 20, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_16 :
    lm3HiB11ba_odBoxOk 7 ⟨20, 22, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_17 :
    lm3HiB11ba_odBoxOk 7 ⟨22, 24, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_18 :
    lm3HiB11ba_odBoxOk 7 ⟨24, 28, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od7_19 :
    lm3HiB11ba_odBoxOk 7 ⟨28, 32, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 7
      32 1 8 1 lm3HiB11ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od7_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od8_0 :
    lm3HiB11ba_odBoxOk 8 ⟨18, 19, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_1 :
    lm3HiB11ba_odBoxOk 8 ⟨38, 39, 4, 23, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_2 :
    lm3HiB11ba_odBoxOk 8 ⟨39, 41, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_3 :
    lm3HiB11ba_odBoxOk 8 ⟨41, 43, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_4 :
    lm3HiB11ba_odBoxOk 8 ⟨43, 45, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_5 :
    lm3HiB11ba_odBoxOk 8 ⟨45, 49, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_6 :
    lm3HiB11ba_odBoxOk 8 ⟨49, 53, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_7 :
    lm3HiB11ba_odBoxOk 8 ⟨53, 57, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_8 :
    lm3HiB11ba_odBoxOk 8 ⟨57, 61, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_9 :
    lm3HiB11ba_odBoxOk 8 ⟨61, 69, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_10 :
    lm3HiB11ba_odBoxOk 8 ⟨69, 77, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_11 :
    lm3HiB11ba_odBoxOk 8 ⟨77, 85, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_12 :
    lm3HiB11ba_odBoxOk 8 ⟨85, 93, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_13 :
    lm3HiB11ba_odBoxOk 8 ⟨93, 101, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_14 :
    lm3HiB11ba_odBoxOk 8 ⟨101, 117, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od8_15 :
    lm3HiB11ba_odBoxOk 8 ⟨117, 128, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 8
      32 1 9 1 lm3HiB11ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od9_0 :
    lm3HiB11ba_odBoxOk 9 ⟨40, 41, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_1 :
    lm3HiB11ba_odBoxOk 9 ⟨41, 42, 4, 22, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_2 :
    lm3HiB11ba_odBoxOk 9 ⟨42, 43, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_3 :
    lm3HiB11ba_odBoxOk 9 ⟨43, 44, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_4 :
    lm3HiB11ba_odBoxOk 9 ⟨44, 45, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_5 :
    lm3HiB11ba_odBoxOk 9 ⟨45, 47, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_6 :
    lm3HiB11ba_odBoxOk 9 ⟨47, 49, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_7 :
    lm3HiB11ba_odBoxOk 9 ⟨49, 51, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_8 :
    lm3HiB11ba_odBoxOk 9 ⟨51, 55, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_9 :
    lm3HiB11ba_odBoxOk 9 ⟨55, 59, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_10 :
    lm3HiB11ba_odBoxOk 9 ⟨59, 63, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_11 :
    lm3HiB11ba_odBoxOk 9 ⟨63, 71, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_12 :
    lm3HiB11ba_odBoxOk 9 ⟨71, 79, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_13 :
    lm3HiB11ba_odBoxOk 9 ⟨79, 87, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_14 :
    lm3HiB11ba_odBoxOk 9 ⟨87, 95, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_15 :
    lm3HiB11ba_odBoxOk 9 ⟨95, 111, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_16 :
    lm3HiB11ba_odBoxOk 9 ⟨111, 127, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od9_17 :
    lm3HiB11ba_odBoxOk 9 ⟨127, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 9
      32 1 10 1 lm3HiB11ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od10_0 :
    lm3HiB11ba_odBoxOk 10 ⟨22, 23, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_1 :
    lm3HiB11ba_odBoxOk 10 ⟨46, 47, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_2 :
    lm3HiB11ba_odBoxOk 10 ⟨47, 49, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_3 :
    lm3HiB11ba_odBoxOk 10 ⟨49, 51, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_4 :
    lm3HiB11ba_odBoxOk 10 ⟨51, 55, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_5 :
    lm3HiB11ba_odBoxOk 10 ⟨55, 59, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_6 :
    lm3HiB11ba_odBoxOk 10 ⟨59, 63, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_7 :
    lm3HiB11ba_odBoxOk 10 ⟨63, 67, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_8 :
    lm3HiB11ba_odBoxOk 10 ⟨67, 75, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_9 :
    lm3HiB11ba_odBoxOk 10 ⟨75, 83, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_10 :
    lm3HiB11ba_odBoxOk 10 ⟨83, 91, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_11 :
    lm3HiB11ba_odBoxOk 10 ⟨91, 99, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_12 :
    lm3HiB11ba_odBoxOk 10 ⟨99, 115, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od10_13 :
    lm3HiB11ba_odBoxOk 10 ⟨115, 128, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 10
      32 1 11 1 lm3HiB11ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od10_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od11_0 :
    lm3HiB11ba_odBoxOk 11 ⟨48, 49, 4, 20, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_1 :
    lm3HiB11ba_odBoxOk 11 ⟨49, 51, 4, 20, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_2 :
    lm3HiB11ba_odBoxOk 11 ⟨51, 52, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_3 :
    lm3HiB11ba_odBoxOk 11 ⟨26, 27, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_4 :
    lm3HiB11ba_odBoxOk 11 ⟨27, 28, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_5 :
    lm3HiB11ba_odBoxOk 11 ⟨28, 29, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_6 :
    lm3HiB11ba_odBoxOk 11 ⟨29, 31, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_7 :
    lm3HiB11ba_odBoxOk 11 ⟨31, 33, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_8 :
    lm3HiB11ba_odBoxOk 11 ⟨33, 35, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_9 :
    lm3HiB11ba_odBoxOk 11 ⟨35, 39, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_10 :
    lm3HiB11ba_odBoxOk 11 ⟨39, 43, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_11 :
    lm3HiB11ba_odBoxOk 11 ⟨43, 47, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_12 :
    lm3HiB11ba_odBoxOk 11 ⟨47, 51, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_13 :
    lm3HiB11ba_odBoxOk 11 ⟨51, 59, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od11_14 :
    lm3HiB11ba_odBoxOk 11 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 11
      32 1 12 1 lm3HiB11ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od11_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od12_0 :
    lm3HiB11ba_odBoxOk 12 ⟨26, 27, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_1 :
    lm3HiB11ba_odBoxOk 12 ⟨54, 55, 4, 19, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_2 :
    lm3HiB11ba_odBoxOk 12 ⟨55, 57, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_3 :
    lm3HiB11ba_odBoxOk 12 ⟨57, 59, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_4 :
    lm3HiB11ba_odBoxOk 12 ⟨59, 63, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_5 :
    lm3HiB11ba_odBoxOk 12 ⟨63, 67, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_6 :
    lm3HiB11ba_odBoxOk 12 ⟨67, 71, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_7 :
    lm3HiB11ba_odBoxOk 12 ⟨71, 79, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_8 :
    lm3HiB11ba_odBoxOk 12 ⟨79, 87, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_9 :
    lm3HiB11ba_odBoxOk 12 ⟨87, 95, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_10 :
    lm3HiB11ba_odBoxOk 12 ⟨95, 103, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_11 :
    lm3HiB11ba_odBoxOk 12 ⟨103, 119, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od12_12 :
    lm3HiB11ba_odBoxOk 12 ⟨119, 128, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 12
      32 1 13 1 lm3HiB11ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od12_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od13_0 :
    lm3HiB11ba_odBoxOk 13 ⟨56, 57, 4, 18, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_1 :
    lm3HiB11ba_odBoxOk 13 ⟨57, 59, 4, 18, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_2 :
    lm3HiB11ba_odBoxOk 13 ⟨59, 60, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_3 :
    lm3HiB11ba_odBoxOk 13 ⟨30, 31, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_4 :
    lm3HiB11ba_odBoxOk 13 ⟨31, 32, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_5 :
    lm3HiB11ba_odBoxOk 13 ⟨32, 33, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_6 :
    lm3HiB11ba_odBoxOk 13 ⟨33, 35, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_7 :
    lm3HiB11ba_odBoxOk 13 ⟨35, 37, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_8 :
    lm3HiB11ba_odBoxOk 13 ⟨37, 39, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_9 :
    lm3HiB11ba_odBoxOk 13 ⟨39, 43, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_10 :
    lm3HiB11ba_odBoxOk 13 ⟨43, 47, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_11 :
    lm3HiB11ba_odBoxOk 13 ⟨47, 51, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_12 :
    lm3HiB11ba_odBoxOk 13 ⟨51, 55, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_13 :
    lm3HiB11ba_odBoxOk 13 ⟨55, 63, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od13_14 :
    lm3HiB11ba_odBoxOk 13 ⟨63, 64, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 13
      32 1 14 1 lm3HiB11ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od14_0 :
    lm3HiB11ba_odBoxOk 14 ⟨30, 31, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_1 :
    lm3HiB11ba_odBoxOk 14 ⟨31, 32, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_2 :
    lm3HiB11ba_odBoxOk 14 ⟨32, 33, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_3 :
    lm3HiB11ba_odBoxOk 14 ⟨33, 35, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_4 :
    lm3HiB11ba_odBoxOk 14 ⟨35, 37, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_5 :
    lm3HiB11ba_odBoxOk 14 ⟨37, 39, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_6 :
    lm3HiB11ba_odBoxOk 14 ⟨39, 43, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_7 :
    lm3HiB11ba_odBoxOk 14 ⟨43, 47, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_8 :
    lm3HiB11ba_odBoxOk 14 ⟨47, 51, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_9 :
    lm3HiB11ba_odBoxOk 14 ⟨51, 55, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_10 :
    lm3HiB11ba_odBoxOk 14 ⟨55, 63, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od14_11 :
    lm3HiB11ba_odBoxOk 14 ⟨63, 64, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 14
      32 1 15 1 lm3HiB11ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od14_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od15_0 :
    lm3HiB11ba_odBoxOk 15 ⟨32, 33, 2, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_1 :
    lm3HiB11ba_odBoxOk 15 ⟨66, 67, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_2 :
    lm3HiB11ba_odBoxOk 15 ⟨67, 69, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_3 :
    lm3HiB11ba_odBoxOk 15 ⟨69, 71, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_4 :
    lm3HiB11ba_odBoxOk 15 ⟨71, 73, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_5 :
    lm3HiB11ba_odBoxOk 15 ⟨73, 77, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_6 :
    lm3HiB11ba_odBoxOk 15 ⟨77, 81, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_7 :
    lm3HiB11ba_odBoxOk 15 ⟨81, 85, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_8 :
    lm3HiB11ba_odBoxOk 15 ⟨85, 93, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_9 :
    lm3HiB11ba_odBoxOk 15 ⟨93, 101, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_10 :
    lm3HiB11ba_odBoxOk 15 ⟨101, 109, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_11 :
    lm3HiB11ba_odBoxOk 15 ⟨109, 125, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od15_12 :
    lm3HiB11ba_odBoxOk 15 ⟨125, 128, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 15
      32 1 16 1 lm3HiB11ba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od16_0 :
    lm3HiB11ba_odBoxOk 16 ⟨34, 35, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_1 :
    lm3HiB11ba_odBoxOk 16 ⟨35, 36, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_2 :
    lm3HiB11ba_odBoxOk 16 ⟨36, 37, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_3 :
    lm3HiB11ba_odBoxOk 16 ⟨37, 39, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_4 :
    lm3HiB11ba_odBoxOk 16 ⟨39, 41, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_5 :
    lm3HiB11ba_odBoxOk 16 ⟨41, 43, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_6 :
    lm3HiB11ba_odBoxOk 16 ⟨43, 47, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_7 :
    lm3HiB11ba_odBoxOk 16 ⟨47, 51, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_8 :
    lm3HiB11ba_odBoxOk 16 ⟨51, 55, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_9 :
    lm3HiB11ba_odBoxOk 16 ⟨55, 59, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od16_10 :
    lm3HiB11ba_odBoxOk 16 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 16
      32 1 17 1 lm3HiB11ba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od16_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od17_0 :
    lm3HiB11ba_odBoxOk 17 ⟨36, 37, 2, 14, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_1 :
    lm3HiB11ba_odBoxOk 17 ⟨74, 75, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_2 :
    lm3HiB11ba_odBoxOk 17 ⟨75, 77, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_3 :
    lm3HiB11ba_odBoxOk 17 ⟨77, 79, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_4 :
    lm3HiB11ba_odBoxOk 17 ⟨79, 81, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_5 :
    lm3HiB11ba_odBoxOk 17 ⟨81, 85, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_6 :
    lm3HiB11ba_odBoxOk 17 ⟨85, 89, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_7 :
    lm3HiB11ba_odBoxOk 17 ⟨89, 93, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_8 :
    lm3HiB11ba_odBoxOk 17 ⟨93, 101, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_9 :
    lm3HiB11ba_odBoxOk 17 ⟨101, 109, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_10 :
    lm3HiB11ba_odBoxOk 17 ⟨109, 117, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od17_11 :
    lm3HiB11ba_odBoxOk 17 ⟨117, 128, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB11ba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 17
      32 1 18 1 lm3HiB11ba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
