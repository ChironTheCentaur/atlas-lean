/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1aOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.162500, 1.181250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..34]` for `botB2bb1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1a_od19_0 :
    botB2bb1a_odBoxOk 19 ⟨40, 41, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_1 :
    botB2bb1a_odBoxOk 19 ⟨82, 83, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_2 :
    botB2bb1a_odBoxOk 19 ⟨83, 85, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_3 :
    botB2bb1a_odBoxOk 19 ⟨85, 87, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_4 :
    botB2bb1a_odBoxOk 19 ⟨87, 91, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_5 :
    botB2bb1a_odBoxOk 19 ⟨91, 95, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_6 :
    botB2bb1a_odBoxOk 19 ⟨95, 99, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_7 :
    botB2bb1a_odBoxOk 19 ⟨99, 107, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_8 :
    botB2bb1a_odBoxOk 19 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_9 :
    botB2bb1a_odBoxOk 19 ⟨115, 123, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_10 :
    botB2bb1a_odBoxOk 19 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_11 :
    botB2bb1a_odBoxOk 19 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 19
      36 1 20 1 botB2bb1a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od20_0 :
    botB2bb1a_odBoxOk 20 ⟨42, 43, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_1 :
    botB2bb1a_odBoxOk 20 ⟨43, 44, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_2 :
    botB2bb1a_odBoxOk 20 ⟨44, 45, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_3 :
    botB2bb1a_odBoxOk 20 ⟨45, 47, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_4 :
    botB2bb1a_odBoxOk 20 ⟨47, 49, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_5 :
    botB2bb1a_odBoxOk 20 ⟨49, 51, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_6 :
    botB2bb1a_odBoxOk 20 ⟨51, 55, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_7 :
    botB2bb1a_odBoxOk 20 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_8 :
    botB2bb1a_odBoxOk 20 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_9 :
    botB2bb1a_odBoxOk 20 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_10 :
    botB2bb1a_odBoxOk 20 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 20
      36 1 21 1 botB2bb1a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od21_0 :
    botB2bb1a_odBoxOk 21 ⟨44, 45, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_1 :
    botB2bb1a_odBoxOk 21 ⟨90, 91, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_2 :
    botB2bb1a_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_3 :
    botB2bb1a_odBoxOk 21 ⟨93, 95, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_4 :
    botB2bb1a_odBoxOk 21 ⟨95, 99, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_5 :
    botB2bb1a_odBoxOk 21 ⟨99, 103, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_6 :
    botB2bb1a_odBoxOk 21 ⟨103, 111, 4, 11, 11, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_7 :
    botB2bb1a_odBoxOk 21 ⟨111, 119, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_8 :
    botB2bb1a_odBoxOk 21 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_9 :
    botB2bb1a_odBoxOk 21 ⟨127, 143, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_10 :
    botB2bb1a_odBoxOk 21 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 21
      36 1 22 1 botB2bb1a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od22_0 :
    botB2bb1a_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_1 :
    botB2bb1a_odBoxOk 22 ⟨47, 48, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_2 :
    botB2bb1a_odBoxOk 22 ⟨24, 25, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_3 :
    botB2bb1a_odBoxOk 22 ⟨25, 26, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_4 :
    botB2bb1a_odBoxOk 22 ⟨26, 27, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_5 :
    botB2bb1a_odBoxOk 22 ⟨27, 29, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_6 :
    botB2bb1a_odBoxOk 22 ⟨29, 31, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_7 :
    botB2bb1a_odBoxOk 22 ⟨31, 33, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_8 :
    botB2bb1a_odBoxOk 22 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 22
      36 1 23 1 botB2bb1a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od22_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od23_0 :
    botB2bb1a_odBoxOk 23 ⟨48, 49, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_1 :
    botB2bb1a_odBoxOk 23 ⟨98, 99, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_2 :
    botB2bb1a_odBoxOk 23 ⟨99, 101, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_3 :
    botB2bb1a_odBoxOk 23 ⟨101, 103, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_4 :
    botB2bb1a_odBoxOk 23 ⟨103, 107, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_5 :
    botB2bb1a_odBoxOk 23 ⟨107, 111, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_6 :
    botB2bb1a_odBoxOk 23 ⟨111, 119, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_7 :
    botB2bb1a_odBoxOk 23 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_8 :
    botB2bb1a_odBoxOk 23 ⟨127, 135, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_9 :
    botB2bb1a_odBoxOk 23 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 23
      36 1 24 1 botB2bb1a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od24_0 :
    botB2bb1a_odBoxOk 24 ⟨50, 51, 2, 11, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_1 :
    botB2bb1a_odBoxOk 24 ⟨51, 52, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_2 :
    botB2bb1a_odBoxOk 24 ⟨26, 27, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_3 :
    botB2bb1a_odBoxOk 24 ⟨27, 28, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_4 :
    botB2bb1a_odBoxOk 24 ⟨28, 29, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_5 :
    botB2bb1a_odBoxOk 24 ⟨29, 31, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_6 :
    botB2bb1a_odBoxOk 24 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_7 :
    botB2bb1a_odBoxOk 24 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 24
      36 1 25 1 botB2bb1a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od25_0 :
    botB2bb1a_odBoxOk 25 ⟨52, 53, 2, 10, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_1 :
    botB2bb1a_odBoxOk 25 ⟨106, 107, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_2 :
    botB2bb1a_odBoxOk 25 ⟨107, 109, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_3 :
    botB2bb1a_odBoxOk 25 ⟨109, 111, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_4 :
    botB2bb1a_odBoxOk 25 ⟨111, 115, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_5 :
    botB2bb1a_odBoxOk 25 ⟨115, 119, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_6 :
    botB2bb1a_odBoxOk 25 ⟨119, 127, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_7 :
    botB2bb1a_odBoxOk 25 ⟨127, 135, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_8 :
    botB2bb1a_odBoxOk 25 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 25
      36 1 26 1 botB2bb1a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od26_0 :
    botB2bb1a_odBoxOk 26 ⟨54, 55, 2, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_1 :
    botB2bb1a_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_2 :
    botB2bb1a_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_3 :
    botB2bb1a_odBoxOk 26 ⟨29, 30, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_4 :
    botB2bb1a_odBoxOk 26 ⟨30, 31, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_5 :
    botB2bb1a_odBoxOk 26 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_6 :
    botB2bb1a_odBoxOk 26 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 26
      36 1 27 1 botB2bb1a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od27_0 :
    botB2bb1a_odBoxOk 27 ⟨56, 57, 2, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_1 :
    botB2bb1a_odBoxOk 27 ⟨57, 58, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_2 :
    botB2bb1a_odBoxOk 27 ⟨58, 59, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_3 :
    botB2bb1a_odBoxOk 27 ⟨59, 61, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_4 :
    botB2bb1a_odBoxOk 27 ⟨61, 63, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_5 :
    botB2bb1a_odBoxOk 27 ⟨63, 67, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_6 :
    botB2bb1a_odBoxOk 27 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 27
      36 1 28 1 botB2bb1a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od27_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od28_0 :
    botB2bb1a_odBoxOk 28 ⟨58, 59, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_1 :
    botB2bb1a_odBoxOk 28 ⟨59, 60, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_2 :
    botB2bb1a_odBoxOk 28 ⟨30, 31, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_3 :
    botB2bb1a_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_4 :
    botB2bb1a_odBoxOk 28 ⟨32, 34, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_5 :
    botB2bb1a_odBoxOk 28 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 28
      36 1 29 1 botB2bb1a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od28_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od29_0 :
    botB2bb1a_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_1 :
    botB2bb1a_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_2 :
    botB2bb1a_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_3 :
    botB2bb1a_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_4 :
    botB2bb1a_odBoxOk 29 ⟨65, 67, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_5 :
    botB2bb1a_odBoxOk 29 ⟨67, 71, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_6 :
    botB2bb1a_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 29
      36 1 30 1 botB2bb1a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od30_0 :
    botB2bb1a_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od30_1 :
    botB2bb1a_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od30_2 :
    botB2bb1a_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od30_3 :
    botB2bb1a_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od30_4 :
    botB2bb1a_odBoxOk 30 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 30
      36 1 31 1 botB2bb1a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od31_0 :
    botB2bb1a_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od31_1 :
    botB2bb1a_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od31_2 :
    botB2bb1a_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od31_3 :
    botB2bb1a_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od31_4 :
    botB2bb1a_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 31
      36 1 32 1 botB2bb1a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od32_0 :
    botB2bb1a_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od32_1 :
    botB2bb1a_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od32_2 :
    botB2bb1a_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od32_3 :
    botB2bb1a_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 32
      36 1 33 1 botB2bb1a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od33_0 :
    botB2bb1a_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od33_1 :
    botB2bb1a_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od33_2 :
    botB2bb1a_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 33
      36 1 34 1 botB2bb1a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_od34_0 :
    botB2bb1a_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od34_1 :
    botB2bb1a_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1a_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000 34
      36 1 35 1 botB2bb1a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1a_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1a_pPos botB2bb1a_pNeg
      botB2bb1a_pPosCol botB2bb1a_pNegCol 10340 10368 23250 23625 20000
      36 1 botB2bb1a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2bb1a_od0_ok
  | 1 => exact botB2bb1a_od1_ok
  | 2 => exact botB2bb1a_od2_ok
  | 3 => exact botB2bb1a_od3_ok
  | 4 => exact botB2bb1a_od4_ok
  | 5 => exact botB2bb1a_od5_ok
  | 6 => exact botB2bb1a_od6_ok
  | 7 => exact botB2bb1a_od7_ok
  | 8 => exact botB2bb1a_od8_ok
  | 9 => exact botB2bb1a_od9_ok
  | 10 => exact botB2bb1a_od10_ok
  | 11 => exact botB2bb1a_od11_ok
  | 12 => exact botB2bb1a_od12_ok
  | 13 => exact botB2bb1a_od13_ok
  | 14 => exact botB2bb1a_od14_ok
  | 15 => exact botB2bb1a_od15_ok
  | 16 => exact botB2bb1a_od16_ok
  | 17 => exact botB2bb1a_od17_ok
  | 18 => exact botB2bb1a_od18_ok
  | 19 => exact botB2bb1a_od19_ok
  | 20 => exact botB2bb1a_od20_ok
  | 21 => exact botB2bb1a_od21_ok
  | 22 => exact botB2bb1a_od22_ok
  | 23 => exact botB2bb1a_od23_ok
  | 24 => exact botB2bb1a_od24_ok
  | 25 => exact botB2bb1a_od25_ok
  | 26 => exact botB2bb1a_od26_ok
  | 27 => exact botB2bb1a_od27_ok
  | 28 => exact botB2bb1a_od28_ok
  | 29 => exact botB2bb1a_od29_ok
  | 30 => exact botB2bb1a_od30_ok
  | 31 => exact botB2bb1a_od31_ok
  | 32 => exact botB2bb1a_od32_ok
  | 33 => exact botB2bb1a_od33_ok
  | 34 => exact botB2bb1a_od34_ok
  | _ + 35 => simp [botB2bb1a_oddSpins] at hℓ

theorem botB2bb1a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10340 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10368 : ℝ) / 20000)
    (he0 : (23250 : ℝ) / 20000 ≤ de) (he1 : de ≤ (23625 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2bb1a_excluded_of_parts
    botB2bb1a_coneE_ok botB2bb1a_coneP_ok botB2bb1a_coneN_ok
    botB2bb1a_even_ok
    botB2bb1a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
