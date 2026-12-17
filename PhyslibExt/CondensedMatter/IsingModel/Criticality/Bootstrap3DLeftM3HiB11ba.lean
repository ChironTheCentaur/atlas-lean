/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [1.11875, 1.134375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..30]` for `lm3HiB11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11ba_od18_0 :
    lm3HiB11ba_odBoxOk 18 ⟨38, 39, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_1 :
    lm3HiB11ba_odBoxOk 18 ⟨39, 40, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_2 :
    lm3HiB11ba_odBoxOk 18 ⟨40, 41, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_3 :
    lm3HiB11ba_odBoxOk 18 ⟨41, 43, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_4 :
    lm3HiB11ba_odBoxOk 18 ⟨43, 45, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_5 :
    lm3HiB11ba_odBoxOk 18 ⟨45, 47, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_6 :
    lm3HiB11ba_odBoxOk 18 ⟨47, 51, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_7 :
    lm3HiB11ba_odBoxOk 18 ⟨51, 55, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_8 :
    lm3HiB11ba_odBoxOk 18 ⟨55, 59, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_9 :
    lm3HiB11ba_odBoxOk 18 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 18
      32 1 19 1 lm3HiB11ba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od18_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od19_0 :
    lm3HiB11ba_odBoxOk 19 ⟨40, 41, 2, 12, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_1 :
    lm3HiB11ba_odBoxOk 19 ⟨82, 83, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_2 :
    lm3HiB11ba_odBoxOk 19 ⟨83, 85, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_3 :
    lm3HiB11ba_odBoxOk 19 ⟨85, 87, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_4 :
    lm3HiB11ba_odBoxOk 19 ⟨87, 91, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_5 :
    lm3HiB11ba_odBoxOk 19 ⟨91, 95, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_6 :
    lm3HiB11ba_odBoxOk 19 ⟨95, 99, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_7 :
    lm3HiB11ba_odBoxOk 19 ⟨99, 107, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_8 :
    lm3HiB11ba_odBoxOk 19 ⟨107, 115, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_9 :
    lm3HiB11ba_odBoxOk 19 ⟨115, 128, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 19
      32 1 20 1 lm3HiB11ba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od19_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od20_0 :
    lm3HiB11ba_odBoxOk 20 ⟨42, 43, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_1 :
    lm3HiB11ba_odBoxOk 20 ⟨43, 44, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_2 :
    lm3HiB11ba_odBoxOk 20 ⟨44, 45, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_3 :
    lm3HiB11ba_odBoxOk 20 ⟨45, 47, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_4 :
    lm3HiB11ba_odBoxOk 20 ⟨47, 49, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_5 :
    lm3HiB11ba_odBoxOk 20 ⟨49, 51, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_6 :
    lm3HiB11ba_odBoxOk 20 ⟨51, 55, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_7 :
    lm3HiB11ba_odBoxOk 20 ⟨55, 59, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_8 :
    lm3HiB11ba_odBoxOk 20 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 20
      32 1 21 1 lm3HiB11ba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od20_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od21_0 :
    lm3HiB11ba_odBoxOk 21 ⟨44, 45, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_1 :
    lm3HiB11ba_odBoxOk 21 ⟨90, 91, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_2 :
    lm3HiB11ba_odBoxOk 21 ⟨91, 93, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_3 :
    lm3HiB11ba_odBoxOk 21 ⟨93, 95, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_4 :
    lm3HiB11ba_odBoxOk 21 ⟨95, 99, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_5 :
    lm3HiB11ba_odBoxOk 21 ⟨99, 103, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_6 :
    lm3HiB11ba_odBoxOk 21 ⟨103, 107, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_7 :
    lm3HiB11ba_odBoxOk 21 ⟨107, 115, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_8 :
    lm3HiB11ba_odBoxOk 21 ⟨230, 243, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_9 :
    lm3HiB11ba_odBoxOk 21 ⟨243, 256, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 21
      32 1 22 1 lm3HiB11ba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od21_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od22_0 :
    lm3HiB11ba_odBoxOk 22 ⟨46, 47, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_1 :
    lm3HiB11ba_odBoxOk 22 ⟨47, 48, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_2 :
    lm3HiB11ba_odBoxOk 22 ⟨48, 49, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_3 :
    lm3HiB11ba_odBoxOk 22 ⟨49, 51, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_4 :
    lm3HiB11ba_odBoxOk 22 ⟨51, 53, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_5 :
    lm3HiB11ba_odBoxOk 22 ⟨53, 55, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_6 :
    lm3HiB11ba_odBoxOk 22 ⟨55, 59, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_7 :
    lm3HiB11ba_odBoxOk 22 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 22
      32 1 23 1 lm3HiB11ba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od22_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od23_0 :
    lm3HiB11ba_odBoxOk 23 ⟨48, 49, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_1 :
    lm3HiB11ba_odBoxOk 23 ⟨98, 99, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_2 :
    lm3HiB11ba_odBoxOk 23 ⟨99, 101, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_3 :
    lm3HiB11ba_odBoxOk 23 ⟨101, 103, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_4 :
    lm3HiB11ba_odBoxOk 23 ⟨103, 107, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_5 :
    lm3HiB11ba_odBoxOk 23 ⟨107, 111, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_6 :
    lm3HiB11ba_odBoxOk 23 ⟨111, 119, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_7 :
    lm3HiB11ba_odBoxOk 23 ⟨119, 128, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 23
      32 1 24 1 lm3HiB11ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od23_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od24_0 :
    lm3HiB11ba_odBoxOk 24 ⟨50, 51, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_1 :
    lm3HiB11ba_odBoxOk 24 ⟨51, 52, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_2 :
    lm3HiB11ba_odBoxOk 24 ⟨26, 27, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_3 :
    lm3HiB11ba_odBoxOk 24 ⟨27, 28, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_4 :
    lm3HiB11ba_odBoxOk 24 ⟨28, 29, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_5 :
    lm3HiB11ba_odBoxOk 24 ⟨29, 31, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_6 :
    lm3HiB11ba_odBoxOk 24 ⟨31, 32, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 24
      32 1 25 1 lm3HiB11ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od24_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od25_0 :
    lm3HiB11ba_odBoxOk 25 ⟨52, 53, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_1 :
    lm3HiB11ba_odBoxOk 25 ⟨106, 107, 4, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_2 :
    lm3HiB11ba_odBoxOk 25 ⟨107, 109, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_3 :
    lm3HiB11ba_odBoxOk 25 ⟨109, 113, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_4 :
    lm3HiB11ba_odBoxOk 25 ⟨113, 117, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_5 :
    lm3HiB11ba_odBoxOk 25 ⟨117, 121, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_6 :
    lm3HiB11ba_odBoxOk 25 ⟨121, 128, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 25
      32 1 26 1 lm3HiB11ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od25_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od26_0 :
    lm3HiB11ba_odBoxOk 26 ⟨54, 55, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od26_1 :
    lm3HiB11ba_odBoxOk 26 ⟨55, 56, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od26_2 :
    lm3HiB11ba_odBoxOk 26 ⟨28, 29, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od26_3 :
    lm3HiB11ba_odBoxOk 26 ⟨29, 30, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od26_4 :
    lm3HiB11ba_odBoxOk 26 ⟨30, 32, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 26
      32 1 27 1 lm3HiB11ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od26_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od27_0 :
    lm3HiB11ba_odBoxOk 27 ⟨56, 57, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od27_1 :
    lm3HiB11ba_odBoxOk 27 ⟨57, 58, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od27_2 :
    lm3HiB11ba_odBoxOk 27 ⟨58, 59, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od27_3 :
    lm3HiB11ba_odBoxOk 27 ⟨59, 61, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od27_4 :
    lm3HiB11ba_odBoxOk 27 ⟨61, 64, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 27
      32 1 28 1 lm3HiB11ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od27_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od28_0 :
    lm3HiB11ba_odBoxOk 28 ⟨58, 59, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od28_1 :
    lm3HiB11ba_odBoxOk 28 ⟨59, 60, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od28_2 :
    lm3HiB11ba_odBoxOk 28 ⟨30, 31, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od28_3 :
    lm3HiB11ba_odBoxOk 28 ⟨31, 32, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 28
      32 1 29 1 lm3HiB11ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od28_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od29_0 :
    lm3HiB11ba_odBoxOk 29 ⟨60, 61, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od29_1 :
    lm3HiB11ba_odBoxOk 29 ⟨61, 62, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od29_2 :
    lm3HiB11ba_odBoxOk 29 ⟨31, 32, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 29
      32 1 30 1 lm3HiB11ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od29_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_od30_0 :
    lm3HiB11ba_odBoxOk 30 ⟨62, 63, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od30_1 :
    lm3HiB11ba_odBoxOk 30 ⟨63, 64, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11ba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000 30
      32 1 31 1 lm3HiB11ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11ba_od30_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11ba_pPos lm3HiB11ba_pNeg
      lm3HiB11ba_pPosCol lm3HiB11ba_pNegCol 4072 4096 8950 9075 8000
      32 1 lm3HiB11ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiB11ba_od0_ok
  | 1 => exact lm3HiB11ba_od1_ok
  | 2 => exact lm3HiB11ba_od2_ok
  | 3 => exact lm3HiB11ba_od3_ok
  | 4 => exact lm3HiB11ba_od4_ok
  | 5 => exact lm3HiB11ba_od5_ok
  | 6 => exact lm3HiB11ba_od6_ok
  | 7 => exact lm3HiB11ba_od7_ok
  | 8 => exact lm3HiB11ba_od8_ok
  | 9 => exact lm3HiB11ba_od9_ok
  | 10 => exact lm3HiB11ba_od10_ok
  | 11 => exact lm3HiB11ba_od11_ok
  | 12 => exact lm3HiB11ba_od12_ok
  | 13 => exact lm3HiB11ba_od13_ok
  | 14 => exact lm3HiB11ba_od14_ok
  | 15 => exact lm3HiB11ba_od15_ok
  | 16 => exact lm3HiB11ba_od16_ok
  | 17 => exact lm3HiB11ba_od17_ok
  | 18 => exact lm3HiB11ba_od18_ok
  | 19 => exact lm3HiB11ba_od19_ok
  | 20 => exact lm3HiB11ba_od20_ok
  | 21 => exact lm3HiB11ba_od21_ok
  | 22 => exact lm3HiB11ba_od22_ok
  | 23 => exact lm3HiB11ba_od23_ok
  | 24 => exact lm3HiB11ba_od24_ok
  | 25 => exact lm3HiB11ba_od25_ok
  | 26 => exact lm3HiB11ba_od26_ok
  | 27 => exact lm3HiB11ba_od27_ok
  | 28 => exact lm3HiB11ba_od28_ok
  | 29 => exact lm3HiB11ba_od29_ok
  | 30 => exact lm3HiB11ba_od30_ok
  | _ + 31 => simp [lm3HiB11ba_oddSpins] at hℓ

theorem lm3HiB11ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4072 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4096 : ℝ) / 8000)
    (he0 : (8950 : ℝ) / 8000 ≤ de) (he1 : de ≤ (9075 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiB11ba_excluded_of_parts
    lm3HiB11ba_coneE_ok lm3HiB11ba_coneP_ok lm3HiB11ba_coneN_ok
    lm3HiB11ba_even_ok
    lm3HiB11ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
