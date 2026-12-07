/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1aCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5170, 0.5184] x [1.0875, 1.1062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..31]` for `botB2ba1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1a_od19_0 :
    botB2ba1a_odBoxOk 19 ⟨40, 41, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_1 :
    botB2ba1a_odBoxOk 19 ⟨82, 83, 4, 20, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_2 :
    botB2ba1a_odBoxOk 19 ⟨83, 85, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_3 :
    botB2ba1a_odBoxOk 19 ⟨85, 87, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_4 :
    botB2ba1a_odBoxOk 19 ⟨87, 91, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_5 :
    botB2ba1a_odBoxOk 19 ⟨91, 95, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_6 :
    botB2ba1a_odBoxOk 19 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_7 :
    botB2ba1a_odBoxOk 19 ⟨99, 107, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_8 :
    botB2ba1a_odBoxOk 19 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_9 :
    botB2ba1a_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_10 :
    botB2ba1a_odBoxOk 19 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_11 :
    botB2ba1a_odBoxOk 19 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od19_12 :
    botB2ba1a_odBoxOk 19 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 19
      40 1 20 1 botB2ba1a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od20_0 :
    botB2ba1a_odBoxOk 20 ⟨42, 43, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_1 :
    botB2ba1a_odBoxOk 20 ⟨43, 44, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_2 :
    botB2ba1a_odBoxOk 20 ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_3 :
    botB2ba1a_odBoxOk 20 ⟨23, 24, 1, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_4 :
    botB2ba1a_odBoxOk 20 ⟨24, 25, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_5 :
    botB2ba1a_odBoxOk 20 ⟨25, 27, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_6 :
    botB2ba1a_odBoxOk 20 ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_7 :
    botB2ba1a_odBoxOk 20 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_8 :
    botB2ba1a_odBoxOk 20 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_9 :
    botB2ba1a_odBoxOk 20 ⟨33, 37, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od20_10 :
    botB2ba1a_odBoxOk 20 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 20
      40 1 21 1 botB2ba1a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od21_0 :
    botB2ba1a_odBoxOk 21 ⟨44, 45, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_1 :
    botB2ba1a_odBoxOk 21 ⟨45, 46, 2, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_2 :
    botB2ba1a_odBoxOk 21 ⟨46, 47, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_3 :
    botB2ba1a_odBoxOk 21 ⟨47, 49, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_4 :
    botB2ba1a_odBoxOk 21 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_5 :
    botB2ba1a_odBoxOk 21 ⟨51, 53, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_6 :
    botB2ba1a_odBoxOk 21 ⟨53, 57, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_7 :
    botB2ba1a_odBoxOk 21 ⟨57, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_8 :
    botB2ba1a_odBoxOk 21 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_9 :
    botB2ba1a_odBoxOk 21 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od21_10 :
    botB2ba1a_odBoxOk 21 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 21
      40 1 22 1 botB2ba1a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od22_0 :
    botB2ba1a_odBoxOk 22 ⟨46, 47, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_1 :
    botB2ba1a_odBoxOk 22 ⟨47, 48, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_2 :
    botB2ba1a_odBoxOk 22 ⟨24, 25, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_3 :
    botB2ba1a_odBoxOk 22 ⟨25, 26, 1, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_4 :
    botB2ba1a_odBoxOk 22 ⟨26, 27, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_5 :
    botB2ba1a_odBoxOk 22 ⟨27, 29, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_6 :
    botB2ba1a_odBoxOk 22 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_7 :
    botB2ba1a_odBoxOk 22 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_8 :
    botB2ba1a_odBoxOk 22 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_9 :
    botB2ba1a_odBoxOk 22 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od22_10 :
    botB2ba1a_odBoxOk 22 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 22
      40 1 23 1 botB2ba1a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od23_0 :
    botB2ba1a_odBoxOk 23 ⟨48, 49, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_1 :
    botB2ba1a_odBoxOk 23 ⟨49, 50, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_2 :
    botB2ba1a_odBoxOk 23 ⟨50, 51, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_3 :
    botB2ba1a_odBoxOk 23 ⟨51, 53, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_4 :
    botB2ba1a_odBoxOk 23 ⟨53, 55, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_5 :
    botB2ba1a_odBoxOk 23 ⟨55, 57, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_6 :
    botB2ba1a_odBoxOk 23 ⟨57, 61, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_7 :
    botB2ba1a_odBoxOk 23 ⟨61, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_8 :
    botB2ba1a_odBoxOk 23 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_9 :
    botB2ba1a_odBoxOk 23 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od23_10 :
    botB2ba1a_odBoxOk 23 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 23
      40 1 24 1 botB2ba1a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od23_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od24_0 :
    botB2ba1a_odBoxOk 24 ⟨50, 51, 2, 15, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_1 :
    botB2ba1a_odBoxOk 24 ⟨51, 52, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_2 :
    botB2ba1a_odBoxOk 24 ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_3 :
    botB2ba1a_odBoxOk 24 ⟨27, 28, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_4 :
    botB2ba1a_odBoxOk 24 ⟨28, 29, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_5 :
    botB2ba1a_odBoxOk 24 ⟨29, 31, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_6 :
    botB2ba1a_odBoxOk 24 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_7 :
    botB2ba1a_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_8 :
    botB2ba1a_odBoxOk 24 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od24_9 :
    botB2ba1a_odBoxOk 24 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 24
      40 1 25 1 botB2ba1a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od25_0 :
    botB2ba1a_odBoxOk 25 ⟨52, 53, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_1 :
    botB2ba1a_odBoxOk 25 ⟨53, 54, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_2 :
    botB2ba1a_odBoxOk 25 ⟨54, 55, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_3 :
    botB2ba1a_odBoxOk 25 ⟨55, 57, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_4 :
    botB2ba1a_odBoxOk 25 ⟨57, 59, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_5 :
    botB2ba1a_odBoxOk 25 ⟨59, 61, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_6 :
    botB2ba1a_odBoxOk 25 ⟨61, 65, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_7 :
    botB2ba1a_odBoxOk 25 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_8 :
    botB2ba1a_odBoxOk 25 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od25_9 :
    botB2ba1a_odBoxOk 25 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 25
      40 1 26 1 botB2ba1a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od25_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od26_0 :
    botB2ba1a_odBoxOk 26 ⟨54, 55, 2, 13, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_1 :
    botB2ba1a_odBoxOk 26 ⟨55, 56, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_2 :
    botB2ba1a_odBoxOk 26 ⟨28, 29, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_3 :
    botB2ba1a_odBoxOk 26 ⟨29, 30, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_4 :
    botB2ba1a_odBoxOk 26 ⟨30, 31, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_5 :
    botB2ba1a_odBoxOk 26 ⟨31, 33, 1, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_6 :
    botB2ba1a_odBoxOk 26 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_7 :
    botB2ba1a_odBoxOk 26 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od26_8 :
    botB2ba1a_odBoxOk 26 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 26
      40 1 27 1 botB2ba1a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od26_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od27_0 :
    botB2ba1a_odBoxOk 27 ⟨56, 57, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_1 :
    botB2ba1a_odBoxOk 27 ⟨57, 58, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_2 :
    botB2ba1a_odBoxOk 27 ⟨58, 59, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_3 :
    botB2ba1a_odBoxOk 27 ⟨59, 61, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_4 :
    botB2ba1a_odBoxOk 27 ⟨61, 63, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_5 :
    botB2ba1a_odBoxOk 27 ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_6 :
    botB2ba1a_odBoxOk 27 ⟨65, 69, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_7 :
    botB2ba1a_odBoxOk 27 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od27_8 :
    botB2ba1a_odBoxOk 27 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 27
      40 1 28 1 botB2ba1a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od27_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od28_0 :
    botB2ba1a_odBoxOk 28 ⟨58, 59, 2, 11, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_1 :
    botB2ba1a_odBoxOk 28 ⟨59, 60, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_2 :
    botB2ba1a_odBoxOk 28 ⟨30, 31, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_3 :
    botB2ba1a_odBoxOk 28 ⟨31, 32, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_4 :
    botB2ba1a_odBoxOk 28 ⟨32, 33, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_5 :
    botB2ba1a_odBoxOk 28 ⟨33, 35, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_6 :
    botB2ba1a_odBoxOk 28 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od28_7 :
    botB2ba1a_odBoxOk 28 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 28
      40 1 29 1 botB2ba1a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od28_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od29_0 :
    botB2ba1a_odBoxOk 29 ⟨60, 61, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_1 :
    botB2ba1a_odBoxOk 29 ⟨61, 62, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_2 :
    botB2ba1a_odBoxOk 29 ⟨62, 63, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_3 :
    botB2ba1a_odBoxOk 29 ⟨63, 65, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_4 :
    botB2ba1a_odBoxOk 29 ⟨65, 67, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_5 :
    botB2ba1a_odBoxOk 29 ⟨67, 71, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_6 :
    botB2ba1a_odBoxOk 29 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od29_7 :
    botB2ba1a_odBoxOk 29 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 29
      40 1 30 1 botB2ba1a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od29_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od30_0 :
    botB2ba1a_odBoxOk 30 ⟨62, 63, 2, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_1 :
    botB2ba1a_odBoxOk 30 ⟨63, 64, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_2 :
    botB2ba1a_odBoxOk 30 ⟨32, 33, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_3 :
    botB2ba1a_odBoxOk 30 ⟨33, 34, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_4 :
    botB2ba1a_odBoxOk 30 ⟨34, 35, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_5 :
    botB2ba1a_odBoxOk 30 ⟨35, 37, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_6 :
    botB2ba1a_odBoxOk 30 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od30_7 :
    botB2ba1a_odBoxOk 30 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 30
      40 1 31 1 botB2ba1a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1a_od31_0 :
    botB2ba1a_odBoxOk 31 ⟨64, 65, 2, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_1 :
    botB2ba1a_odBoxOk 31 ⟨65, 66, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_2 :
    botB2ba1a_odBoxOk 31 ⟨33, 34, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_3 :
    botB2ba1a_odBoxOk 31 ⟨34, 35, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_4 :
    botB2ba1a_odBoxOk 31 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_5 :
    botB2ba1a_odBoxOk 31 ⟨36, 38, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1a_od31_6 :
    botB2ba1a_odBoxOk 31 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1a_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1a_pPos botB2ba1a_pNeg
      botB2ba1a_pPosCol botB2ba1a_pNegCol 10340 10368 21750 22125 20000 31
      40 1 32 1 botB2ba1a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1a_od31_6 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
