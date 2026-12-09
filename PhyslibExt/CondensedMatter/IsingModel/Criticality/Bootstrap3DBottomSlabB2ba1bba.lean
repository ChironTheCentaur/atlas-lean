/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaOdd3

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [22..42]` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_od22_0 :
    botB2ba1bba_odBoxOk 22 ⟨46, 47, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_1 :
    botB2ba1bba_odBoxOk 22 ⟨47, 48, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_2 :
    botB2ba1bba_odBoxOk 22 ⟨24, 25, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_3 :
    botB2ba1bba_odBoxOk 22 ⟨25, 26, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_4 :
    botB2ba1bba_odBoxOk 22 ⟨26, 27, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_5 :
    botB2ba1bba_odBoxOk 22 ⟨27, 29, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_6 :
    botB2ba1bba_odBoxOk 22 ⟨29, 31, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_7 :
    botB2ba1bba_odBoxOk 22 ⟨31, 33, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_8 :
    botB2ba1bba_odBoxOk 22 ⟨33, 35, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_9 :
    botB2ba1bba_odBoxOk 22 ⟨35, 39, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_10 :
    botB2ba1bba_odBoxOk 22 ⟨39, 43, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_11 :
    botB2ba1bba_odBoxOk 22 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 22
      44 1 23 1 botB2ba1bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od22_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od23_0 :
    botB2ba1bba_odBoxOk 23 ⟨48, 49, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_1 :
    botB2ba1bba_odBoxOk 23 ⟨49, 50, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_2 :
    botB2ba1bba_odBoxOk 23 ⟨50, 51, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_3 :
    botB2ba1bba_odBoxOk 23 ⟨51, 53, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_4 :
    botB2ba1bba_odBoxOk 23 ⟨53, 55, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_5 :
    botB2ba1bba_odBoxOk 23 ⟨55, 57, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_6 :
    botB2ba1bba_odBoxOk 23 ⟨57, 61, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_7 :
    botB2ba1bba_odBoxOk 23 ⟨61, 65, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_8 :
    botB2ba1bba_odBoxOk 23 ⟨65, 69, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_9 :
    botB2ba1bba_odBoxOk 23 ⟨69, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_10 :
    botB2ba1bba_odBoxOk 23 ⟨77, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_11 :
    botB2ba1bba_odBoxOk 23 ⟨85, 88, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 23
      44 1 24 1 botB2ba1bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od23_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od24_0 :
    botB2ba1bba_odBoxOk 24 ⟨50, 51, 2, 19, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_1 :
    botB2ba1bba_odBoxOk 24 ⟨51, 52, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_2 :
    botB2ba1bba_odBoxOk 24 ⟨26, 27, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_3 :
    botB2ba1bba_odBoxOk 24 ⟨27, 28, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_4 :
    botB2ba1bba_odBoxOk 24 ⟨28, 29, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_5 :
    botB2ba1bba_odBoxOk 24 ⟨29, 31, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_6 :
    botB2ba1bba_odBoxOk 24 ⟨31, 33, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_7 :
    botB2ba1bba_odBoxOk 24 ⟨33, 35, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_8 :
    botB2ba1bba_odBoxOk 24 ⟨35, 37, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_9 :
    botB2ba1bba_odBoxOk 24 ⟨37, 41, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_10 :
    botB2ba1bba_odBoxOk 24 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 24
      44 1 25 1 botB2ba1bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od24_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od25_0 :
    botB2ba1bba_odBoxOk 25 ⟨52, 53, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_1 :
    botB2ba1bba_odBoxOk 25 ⟨53, 54, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_2 :
    botB2ba1bba_odBoxOk 25 ⟨54, 55, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_3 :
    botB2ba1bba_odBoxOk 25 ⟨55, 57, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_4 :
    botB2ba1bba_odBoxOk 25 ⟨57, 59, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_5 :
    botB2ba1bba_odBoxOk 25 ⟨59, 61, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_6 :
    botB2ba1bba_odBoxOk 25 ⟨61, 65, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_7 :
    botB2ba1bba_odBoxOk 25 ⟨65, 69, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_8 :
    botB2ba1bba_odBoxOk 25 ⟨69, 73, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_9 :
    botB2ba1bba_odBoxOk 25 ⟨73, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_10 :
    botB2ba1bba_odBoxOk 25 ⟨81, 88, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 25
      44 1 26 1 botB2ba1bba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od25_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od26_0 :
    botB2ba1bba_odBoxOk 26 ⟨54, 55, 2, 17, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_1 :
    botB2ba1bba_odBoxOk 26 ⟨55, 56, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_2 :
    botB2ba1bba_odBoxOk 26 ⟨28, 29, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_3 :
    botB2ba1bba_odBoxOk 26 ⟨29, 30, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_4 :
    botB2ba1bba_odBoxOk 26 ⟨30, 31, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_5 :
    botB2ba1bba_odBoxOk 26 ⟨31, 33, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_6 :
    botB2ba1bba_odBoxOk 26 ⟨33, 35, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_7 :
    botB2ba1bba_odBoxOk 26 ⟨35, 37, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_8 :
    botB2ba1bba_odBoxOk 26 ⟨37, 39, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_9 :
    botB2ba1bba_odBoxOk 26 ⟨39, 43, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_10 :
    botB2ba1bba_odBoxOk 26 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 26
      44 1 27 1 botB2ba1bba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od26_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od27_0 :
    botB2ba1bba_odBoxOk 27 ⟨56, 57, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_1 :
    botB2ba1bba_odBoxOk 27 ⟨57, 58, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_2 :
    botB2ba1bba_odBoxOk 27 ⟨58, 59, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_3 :
    botB2ba1bba_odBoxOk 27 ⟨59, 61, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_4 :
    botB2ba1bba_odBoxOk 27 ⟨61, 63, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_5 :
    botB2ba1bba_odBoxOk 27 ⟨63, 65, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_6 :
    botB2ba1bba_odBoxOk 27 ⟨65, 69, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_7 :
    botB2ba1bba_odBoxOk 27 ⟨69, 73, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_8 :
    botB2ba1bba_odBoxOk 27 ⟨73, 77, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_9 :
    botB2ba1bba_odBoxOk 27 ⟨77, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_10 :
    botB2ba1bba_odBoxOk 27 ⟨85, 88, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 27
      44 1 28 1 botB2ba1bba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od27_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od28_0 :
    botB2ba1bba_odBoxOk 28 ⟨58, 59, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_1 :
    botB2ba1bba_odBoxOk 28 ⟨59, 60, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_2 :
    botB2ba1bba_odBoxOk 28 ⟨30, 31, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_3 :
    botB2ba1bba_odBoxOk 28 ⟨31, 32, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_4 :
    botB2ba1bba_odBoxOk 28 ⟨32, 33, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_5 :
    botB2ba1bba_odBoxOk 28 ⟨33, 35, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_6 :
    botB2ba1bba_odBoxOk 28 ⟨35, 37, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_7 :
    botB2ba1bba_odBoxOk 28 ⟨37, 39, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_8 :
    botB2ba1bba_odBoxOk 28 ⟨39, 41, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_9 :
    botB2ba1bba_odBoxOk 28 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 28
      44 1 29 1 botB2ba1bba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od28_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od29_0 :
    botB2ba1bba_odBoxOk 29 ⟨60, 61, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_1 :
    botB2ba1bba_odBoxOk 29 ⟨61, 62, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_2 :
    botB2ba1bba_odBoxOk 29 ⟨62, 63, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_3 :
    botB2ba1bba_odBoxOk 29 ⟨63, 65, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_4 :
    botB2ba1bba_odBoxOk 29 ⟨65, 67, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_5 :
    botB2ba1bba_odBoxOk 29 ⟨67, 71, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_6 :
    botB2ba1bba_odBoxOk 29 ⟨71, 75, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_7 :
    botB2ba1bba_odBoxOk 29 ⟨75, 79, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_8 :
    botB2ba1bba_odBoxOk 29 ⟨79, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_9 :
    botB2ba1bba_odBoxOk 29 ⟨87, 88, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 29
      44 1 30 1 botB2ba1bba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od29_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od30_0 :
    botB2ba1bba_odBoxOk 30 ⟨62, 63, 2, 13, 13, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_1 :
    botB2ba1bba_odBoxOk 30 ⟨63, 64, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_2 :
    botB2ba1bba_odBoxOk 30 ⟨32, 33, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_3 :
    botB2ba1bba_odBoxOk 30 ⟨33, 34, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_4 :
    botB2ba1bba_odBoxOk 30 ⟨34, 35, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_5 :
    botB2ba1bba_odBoxOk 30 ⟨35, 37, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_6 :
    botB2ba1bba_odBoxOk 30 ⟨37, 39, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_7 :
    botB2ba1bba_odBoxOk 30 ⟨39, 41, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_8 :
    botB2ba1bba_odBoxOk 30 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 30
      44 1 31 1 botB2ba1bba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od30_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od31_0 :
    botB2ba1bba_odBoxOk 31 ⟨64, 65, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_1 :
    botB2ba1bba_odBoxOk 31 ⟨65, 66, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_2 :
    botB2ba1bba_odBoxOk 31 ⟨33, 34, 1, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_3 :
    botB2ba1bba_odBoxOk 31 ⟨34, 35, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_4 :
    botB2ba1bba_odBoxOk 31 ⟨35, 36, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_5 :
    botB2ba1bba_odBoxOk 31 ⟨36, 38, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_6 :
    botB2ba1bba_odBoxOk 31 ⟨38, 40, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_7 :
    botB2ba1bba_odBoxOk 31 ⟨40, 42, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_8 :
    botB2ba1bba_odBoxOk 31 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 31
      44 1 32 1 botB2ba1bba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od31_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od32_0 :
    botB2ba1bba_odBoxOk 32 ⟨66, 67, 2, 11, 11, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_1 :
    botB2ba1bba_odBoxOk 32 ⟨67, 68, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_2 :
    botB2ba1bba_odBoxOk 32 ⟨34, 35, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_3 :
    botB2ba1bba_odBoxOk 32 ⟨35, 36, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_4 :
    botB2ba1bba_odBoxOk 32 ⟨36, 37, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_5 :
    botB2ba1bba_odBoxOk 32 ⟨37, 39, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_6 :
    botB2ba1bba_odBoxOk 32 ⟨39, 41, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_7 :
    botB2ba1bba_odBoxOk 32 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 32
      44 1 33 1 botB2ba1bba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od33_0 :
    botB2ba1bba_odBoxOk 33 ⟨68, 69, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_1 :
    botB2ba1bba_odBoxOk 33 ⟨69, 70, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_2 :
    botB2ba1bba_odBoxOk 33 ⟨35, 36, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_3 :
    botB2ba1bba_odBoxOk 33 ⟨36, 37, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_4 :
    botB2ba1bba_odBoxOk 33 ⟨37, 38, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_5 :
    botB2ba1bba_odBoxOk 33 ⟨38, 40, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_6 :
    botB2ba1bba_odBoxOk 33 ⟨40, 42, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_7 :
    botB2ba1bba_odBoxOk 33 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 33
      44 1 34 1 botB2ba1bba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od33_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od34_0 :
    botB2ba1bba_odBoxOk 34 ⟨70, 71, 2, 9, 9, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_1 :
    botB2ba1bba_odBoxOk 34 ⟨71, 72, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_2 :
    botB2ba1bba_odBoxOk 34 ⟨36, 37, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_3 :
    botB2ba1bba_odBoxOk 34 ⟨37, 38, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_4 :
    botB2ba1bba_odBoxOk 34 ⟨38, 40, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_5 :
    botB2ba1bba_odBoxOk 34 ⟨40, 42, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_6 :
    botB2ba1bba_odBoxOk 34 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 34
      44 1 35 1 botB2ba1bba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od34_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od35_0 :
    botB2ba1bba_odBoxOk 35 ⟨72, 73, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_1 :
    botB2ba1bba_odBoxOk 35 ⟨73, 74, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_2 :
    botB2ba1bba_odBoxOk 35 ⟨37, 38, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_3 :
    botB2ba1bba_odBoxOk 35 ⟨38, 39, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_4 :
    botB2ba1bba_odBoxOk 35 ⟨39, 40, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_5 :
    botB2ba1bba_odBoxOk 35 ⟨40, 42, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_6 :
    botB2ba1bba_odBoxOk 35 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 35
      44 1 36 1 botB2ba1bba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od35_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od36_0 :
    botB2ba1bba_odBoxOk 36 ⟨74, 75, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_1 :
    botB2ba1bba_odBoxOk 36 ⟨75, 76, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_2 :
    botB2ba1bba_odBoxOk 36 ⟨38, 39, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_3 :
    botB2ba1bba_odBoxOk 36 ⟨39, 40, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_4 :
    botB2ba1bba_odBoxOk 36 ⟨40, 42, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_5 :
    botB2ba1bba_odBoxOk 36 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 36
      44 1 37 1 botB2ba1bba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od36_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od37_0 :
    botB2ba1bba_odBoxOk 37 ⟨76, 77, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_1 :
    botB2ba1bba_odBoxOk 37 ⟨77, 78, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_2 :
    botB2ba1bba_odBoxOk 37 ⟨39, 40, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_3 :
    botB2ba1bba_odBoxOk 37 ⟨40, 41, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_4 :
    botB2ba1bba_odBoxOk 37 ⟨41, 43, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_5 :
    botB2ba1bba_odBoxOk 37 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 37
      44 1 38 1 botB2ba1bba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od37_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od38_0 :
    botB2ba1bba_odBoxOk 38 ⟨78, 79, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od38_1 :
    botB2ba1bba_odBoxOk 38 ⟨79, 80, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od38_2 :
    botB2ba1bba_odBoxOk 38 ⟨40, 41, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od38_3 :
    botB2ba1bba_odBoxOk 38 ⟨41, 42, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od38_4 :
    botB2ba1bba_odBoxOk 38 ⟨42, 44, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 38
      44 1 39 1 botB2ba1bba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od38_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od39_0 :
    botB2ba1bba_odBoxOk 39 ⟨80, 81, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od39_1 :
    botB2ba1bba_odBoxOk 39 ⟨81, 82, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od39_2 :
    botB2ba1bba_odBoxOk 39 ⟨41, 42, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od39_3 :
    botB2ba1bba_odBoxOk 39 ⟨42, 43, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od39_4 :
    botB2ba1bba_odBoxOk 39 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od39_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 39
      44 1 40 1 botB2ba1bba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od39_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od40_0 :
    botB2ba1bba_odBoxOk 40 ⟨82, 83, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od40_1 :
    botB2ba1bba_odBoxOk 40 ⟨83, 84, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od40_2 :
    botB2ba1bba_odBoxOk 40 ⟨42, 43, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od40_3 :
    botB2ba1bba_odBoxOk 40 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od40_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 40
      44 1 41 1 botB2ba1bba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od40_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od41_0 :
    botB2ba1bba_odBoxOk 41 ⟨84, 85, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od41_1 :
    botB2ba1bba_odBoxOk 41 ⟨85, 86, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od41_2 :
    botB2ba1bba_odBoxOk 41 ⟨43, 44, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od41_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 41
      44 1 42 1 botB2ba1bba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od41_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od42_0 :
    botB2ba1bba_odBoxOk 42 ⟨86, 87, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od42_1 :
    botB2ba1bba_odBoxOk 42 ⟨87, 88, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od42_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 42
      44 1 43 1 botB2ba1bba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od42_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000
      44 1 botB2ba1bba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2ba1bba_od0_ok
  | 1 => exact botB2ba1bba_od1_ok
  | 2 => exact botB2ba1bba_od2_ok
  | 3 => exact botB2ba1bba_od3_ok
  | 4 => exact botB2ba1bba_od4_ok
  | 5 => exact botB2ba1bba_od5_ok
  | 6 => exact botB2ba1bba_od6_ok
  | 7 => exact botB2ba1bba_od7_ok
  | 8 => exact botB2ba1bba_od8_ok
  | 9 => exact botB2ba1bba_od9_ok
  | 10 => exact botB2ba1bba_od10_ok
  | 11 => exact botB2ba1bba_od11_ok
  | 12 => exact botB2ba1bba_od12_ok
  | 13 => exact botB2ba1bba_od13_ok
  | 14 => exact botB2ba1bba_od14_ok
  | 15 => exact botB2ba1bba_od15_ok
  | 16 => exact botB2ba1bba_od16_ok
  | 17 => exact botB2ba1bba_od17_ok
  | 18 => exact botB2ba1bba_od18_ok
  | 19 => exact botB2ba1bba_od19_ok
  | 20 => exact botB2ba1bba_od20_ok
  | 21 => exact botB2ba1bba_od21_ok
  | 22 => exact botB2ba1bba_od22_ok
  | 23 => exact botB2ba1bba_od23_ok
  | 24 => exact botB2ba1bba_od24_ok
  | 25 => exact botB2ba1bba_od25_ok
  | 26 => exact botB2ba1bba_od26_ok
  | 27 => exact botB2ba1bba_od27_ok
  | 28 => exact botB2ba1bba_od28_ok
  | 29 => exact botB2ba1bba_od29_ok
  | 30 => exact botB2ba1bba_od30_ok
  | 31 => exact botB2ba1bba_od31_ok
  | 32 => exact botB2ba1bba_od32_ok
  | 33 => exact botB2ba1bba_od33_ok
  | 34 => exact botB2ba1bba_od34_ok
  | 35 => exact botB2ba1bba_od35_ok
  | 36 => exact botB2ba1bba_od36_ok
  | 37 => exact botB2ba1bba_od37_ok
  | 38 => exact botB2ba1bba_od38_ok
  | 39 => exact botB2ba1bba_od39_ok
  | 40 => exact botB2ba1bba_od40_ok
  | 41 => exact botB2ba1bba_od41_ok
  | 42 => exact botB2ba1bba_od42_ok
  | _ + 43 => simp [botB2ba1bba_oddSpins] at hℓ

theorem botB2ba1bba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41360 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (89250 : ℝ) / 80000 ≤ de) (he1 : de ≤ (89625 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2ba1bba_excluded_of_parts
    botB2ba1bba_coneE_ok botB2ba1bba_coneP_ok botB2ba1bba_coneN_ok
    botB2ba1bba_iso_ok
    botB2ba1bba_even_ok
    botB2ba1bba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
