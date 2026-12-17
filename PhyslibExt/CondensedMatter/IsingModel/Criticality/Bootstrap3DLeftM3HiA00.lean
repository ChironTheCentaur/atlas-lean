/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Iso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Odd1

/-!
# Mixed Odd Continuum (Final) for `[0.5060, 0.5090] x [0.9000, 0.9625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..34]` for `lm3HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA00_od19_0 :
    lm3HiA00_odBoxOk 19 ⟨40, 41, 2, 16, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_1 :
    lm3HiA00_odBoxOk 19 ⟨41, 42, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_2 :
    lm3HiA00_odBoxOk 19 ⟨42, 43, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_3 :
    lm3HiA00_odBoxOk 19 ⟨43, 45, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_4 :
    lm3HiA00_odBoxOk 19 ⟨45, 47, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_5 :
    lm3HiA00_odBoxOk 19 ⟨47, 49, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_6 :
    lm3HiA00_odBoxOk 19 ⟨49, 53, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_7 :
    lm3HiA00_odBoxOk 19 ⟨53, 57, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_8 :
    lm3HiA00_odBoxOk 19 ⟨57, 61, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_9 :
    lm3HiA00_odBoxOk 19 ⟨61, 69, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_10 :
    lm3HiA00_odBoxOk 19 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 19
      36 1 20 1 lm3HiA00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od19_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od20_0 :
    lm3HiA00_odBoxOk 20 ⟨42, 43, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_1 :
    lm3HiA00_odBoxOk 20 ⟨43, 44, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_2 :
    lm3HiA00_odBoxOk 20 ⟨22, 23, 1, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_3 :
    lm3HiA00_odBoxOk 20 ⟨23, 24, 1, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_4 :
    lm3HiA00_odBoxOk 20 ⟨24, 25, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_5 :
    lm3HiA00_odBoxOk 20 ⟨25, 27, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_6 :
    lm3HiA00_odBoxOk 20 ⟨27, 29, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_7 :
    lm3HiA00_odBoxOk 20 ⟨29, 31, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_8 :
    lm3HiA00_odBoxOk 20 ⟨31, 33, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_9 :
    lm3HiA00_odBoxOk 20 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 20
      36 1 21 1 lm3HiA00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od20_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od21_0 :
    lm3HiA00_odBoxOk 21 ⟨44, 45, 2, 14, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_1 :
    lm3HiA00_odBoxOk 21 ⟨45, 46, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_2 :
    lm3HiA00_odBoxOk 21 ⟨23, 24, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_3 :
    lm3HiA00_odBoxOk 21 ⟨24, 25, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_4 :
    lm3HiA00_odBoxOk 21 ⟨25, 26, 1, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_5 :
    lm3HiA00_odBoxOk 21 ⟨26, 28, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_6 :
    lm3HiA00_odBoxOk 21 ⟨28, 30, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_7 :
    lm3HiA00_odBoxOk 21 ⟨30, 32, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_8 :
    lm3HiA00_odBoxOk 21 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 21
      36 1 22 1 lm3HiA00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od21_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od22_0 :
    lm3HiA00_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_1 :
    lm3HiA00_odBoxOk 22 ⟨47, 48, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_2 :
    lm3HiA00_odBoxOk 22 ⟨24, 25, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_3 :
    lm3HiA00_odBoxOk 22 ⟨25, 26, 1, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_4 :
    lm3HiA00_odBoxOk 22 ⟨26, 27, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_5 :
    lm3HiA00_odBoxOk 22 ⟨27, 29, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_6 :
    lm3HiA00_odBoxOk 22 ⟨29, 31, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_7 :
    lm3HiA00_odBoxOk 22 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_8 :
    lm3HiA00_odBoxOk 22 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 22
      36 1 23 1 lm3HiA00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od22_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od23_0 :
    lm3HiA00_odBoxOk 23 ⟨48, 49, 2, 12, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_1 :
    lm3HiA00_odBoxOk 23 ⟨49, 50, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_2 :
    lm3HiA00_odBoxOk 23 ⟨25, 26, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_3 :
    lm3HiA00_odBoxOk 23 ⟨26, 27, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_4 :
    lm3HiA00_odBoxOk 23 ⟨27, 28, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_5 :
    lm3HiA00_odBoxOk 23 ⟨28, 30, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_6 :
    lm3HiA00_odBoxOk 23 ⟨30, 32, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_7 :
    lm3HiA00_odBoxOk 23 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_8 :
    lm3HiA00_odBoxOk 23 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 23
      36 1 24 1 lm3HiA00_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od24_0 :
    lm3HiA00_odBoxOk 24 ⟨50, 51, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_1 :
    lm3HiA00_odBoxOk 24 ⟨51, 52, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_2 :
    lm3HiA00_odBoxOk 24 ⟨26, 27, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_3 :
    lm3HiA00_odBoxOk 24 ⟨27, 28, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_4 :
    lm3HiA00_odBoxOk 24 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_5 :
    lm3HiA00_odBoxOk 24 ⟨29, 31, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_6 :
    lm3HiA00_odBoxOk 24 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_7 :
    lm3HiA00_odBoxOk 24 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 24
      36 1 25 1 lm3HiA00_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od25_0 :
    lm3HiA00_odBoxOk 25 ⟨52, 53, 2, 10, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_1 :
    lm3HiA00_odBoxOk 25 ⟨53, 54, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_2 :
    lm3HiA00_odBoxOk 25 ⟨27, 28, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_3 :
    lm3HiA00_odBoxOk 25 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_4 :
    lm3HiA00_odBoxOk 25 ⟨29, 30, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_5 :
    lm3HiA00_odBoxOk 25 ⟨30, 32, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_6 :
    lm3HiA00_odBoxOk 25 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_7 :
    lm3HiA00_odBoxOk 25 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 25
      36 1 26 1 lm3HiA00_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od25_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od26_0 :
    lm3HiA00_odBoxOk 26 ⟨54, 55, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_1 :
    lm3HiA00_odBoxOk 26 ⟨55, 56, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_2 :
    lm3HiA00_odBoxOk 26 ⟨28, 29, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_3 :
    lm3HiA00_odBoxOk 26 ⟨29, 30, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_4 :
    lm3HiA00_odBoxOk 26 ⟨30, 32, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_5 :
    lm3HiA00_odBoxOk 26 ⟨32, 34, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_6 :
    lm3HiA00_odBoxOk 26 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 26
      36 1 27 1 lm3HiA00_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od27_0 :
    lm3HiA00_odBoxOk 27 ⟨56, 57, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_1 :
    lm3HiA00_odBoxOk 27 ⟨57, 58, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_2 :
    lm3HiA00_odBoxOk 27 ⟨29, 30, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_3 :
    lm3HiA00_odBoxOk 27 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_4 :
    lm3HiA00_odBoxOk 27 ⟨31, 33, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_5 :
    lm3HiA00_odBoxOk 27 ⟨66, 69, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_6 :
    lm3HiA00_odBoxOk 27 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 27
      36 1 28 1 lm3HiA00_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od27_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od28_0 :
    lm3HiA00_odBoxOk 28 ⟨58, 59, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_1 :
    lm3HiA00_odBoxOk 28 ⟨59, 60, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_2 :
    lm3HiA00_odBoxOk 28 ⟨30, 31, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_3 :
    lm3HiA00_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_4 :
    lm3HiA00_odBoxOk 28 ⟨32, 34, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_5 :
    lm3HiA00_odBoxOk 28 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 28
      36 1 29 1 lm3HiA00_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od28_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od29_0 :
    lm3HiA00_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_1 :
    lm3HiA00_odBoxOk 29 ⟨61, 62, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_2 :
    lm3HiA00_odBoxOk 29 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_3 :
    lm3HiA00_odBoxOk 29 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_4 :
    lm3HiA00_odBoxOk 29 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_5 :
    lm3HiA00_odBoxOk 29 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 29
      36 1 30 1 lm3HiA00_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od29_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od30_0 :
    lm3HiA00_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od30_1 :
    lm3HiA00_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od30_2 :
    lm3HiA00_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od30_3 :
    lm3HiA00_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od30_4 :
    lm3HiA00_odBoxOk 30 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 30
      36 1 31 1 lm3HiA00_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od31_0 :
    lm3HiA00_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od31_1 :
    lm3HiA00_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od31_2 :
    lm3HiA00_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od31_3 :
    lm3HiA00_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od31_4 :
    lm3HiA00_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 31
      36 1 32 1 lm3HiA00_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od32_0 :
    lm3HiA00_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od32_1 :
    lm3HiA00_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od32_2 :
    lm3HiA00_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od32_3 :
    lm3HiA00_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 32
      36 1 33 1 lm3HiA00_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od33_0 :
    lm3HiA00_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od33_1 :
    lm3HiA00_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od33_2 :
    lm3HiA00_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 33
      36 1 34 1 lm3HiA00_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_od34_0 :
    lm3HiA00_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od34_1 :
    lm3HiA00_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA00_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000 34
      36 1 35 1 lm3HiA00_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA00_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA00_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiA00_pPos lm3HiA00_pNeg
      lm3HiA00_pPosCol lm3HiA00_pNegCol 1012 1018 1800 1925 2000
      36 1 lm3HiA00_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiA00_od0_ok
  | 1 => exact lm3HiA00_od1_ok
  | 2 => exact lm3HiA00_od2_ok
  | 3 => exact lm3HiA00_od3_ok
  | 4 => exact lm3HiA00_od4_ok
  | 5 => exact lm3HiA00_od5_ok
  | 6 => exact lm3HiA00_od6_ok
  | 7 => exact lm3HiA00_od7_ok
  | 8 => exact lm3HiA00_od8_ok
  | 9 => exact lm3HiA00_od9_ok
  | 10 => exact lm3HiA00_od10_ok
  | 11 => exact lm3HiA00_od11_ok
  | 12 => exact lm3HiA00_od12_ok
  | 13 => exact lm3HiA00_od13_ok
  | 14 => exact lm3HiA00_od14_ok
  | 15 => exact lm3HiA00_od15_ok
  | 16 => exact lm3HiA00_od16_ok
  | 17 => exact lm3HiA00_od17_ok
  | 18 => exact lm3HiA00_od18_ok
  | 19 => exact lm3HiA00_od19_ok
  | 20 => exact lm3HiA00_od20_ok
  | 21 => exact lm3HiA00_od21_ok
  | 22 => exact lm3HiA00_od22_ok
  | 23 => exact lm3HiA00_od23_ok
  | 24 => exact lm3HiA00_od24_ok
  | 25 => exact lm3HiA00_od25_ok
  | 26 => exact lm3HiA00_od26_ok
  | 27 => exact lm3HiA00_od27_ok
  | 28 => exact lm3HiA00_od28_ok
  | 29 => exact lm3HiA00_od29_ok
  | 30 => exact lm3HiA00_od30_ok
  | 31 => exact lm3HiA00_od31_ok
  | 32 => exact lm3HiA00_od32_ok
  | 33 => exact lm3HiA00_od33_ok
  | 34 => exact lm3HiA00_od34_ok
  | _ + 35 => simp [lm3HiA00_oddSpins] at hℓ

theorem lm3HiA00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1012 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1018 : ℝ) / 2000)
    (he0 : (1800 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1925 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiA00_excluded_of_parts
    lm3HiA00_coneE_ok lm3HiA00_coneP_ok lm3HiA00_coneN_ok
    lm3HiA00_iso_ok
    lm3HiA00_even_ok
    lm3HiA00_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
