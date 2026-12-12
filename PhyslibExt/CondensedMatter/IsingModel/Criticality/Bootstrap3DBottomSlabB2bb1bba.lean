/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.190625, 1.195312]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..34]` for `botB2bb1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bba_od9_0 :
    botB2bb1bba_odBoxOk 9 ⟨40, 41, 4, 26, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_1 :
    botB2bb1bba_odBoxOk 9 ⟨41, 42, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_2 :
    botB2bb1bba_odBoxOk 9 ⟨42, 43, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_3 :
    botB2bb1bba_odBoxOk 9 ⟨43, 44, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_4 :
    botB2bb1bba_odBoxOk 9 ⟨44, 45, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_5 :
    botB2bb1bba_odBoxOk 9 ⟨45, 47, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_6 :
    botB2bb1bba_odBoxOk 9 ⟨47, 49, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_7 :
    botB2bb1bba_odBoxOk 9 ⟨49, 53, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_8 :
    botB2bb1bba_odBoxOk 9 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_9 :
    botB2bb1bba_odBoxOk 9 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_10 :
    botB2bb1bba_odBoxOk 9 ⟨61, 69, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_11 :
    botB2bb1bba_odBoxOk 9 ⟨69, 77, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_12 :
    botB2bb1bba_odBoxOk 9 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_13 :
    botB2bb1bba_odBoxOk 9 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_14 :
    botB2bb1bba_odBoxOk 9 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_15 :
    botB2bb1bba_odBoxOk 9 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_16 :
    botB2bb1bba_odBoxOk 9 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_17 :
    botB2bb1bba_odBoxOk 9 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 9
      36 1 10 1 botB2bb1bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od10_0 :
    botB2bb1bba_odBoxOk 10 ⟨22, 23, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_1 :
    botB2bb1bba_odBoxOk 10 ⟨46, 47, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_2 :
    botB2bb1bba_odBoxOk 10 ⟨47, 49, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_3 :
    botB2bb1bba_odBoxOk 10 ⟨49, 51, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_4 :
    botB2bb1bba_odBoxOk 10 ⟨51, 55, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_5 :
    botB2bb1bba_odBoxOk 10 ⟨55, 59, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_6 :
    botB2bb1bba_odBoxOk 10 ⟨59, 63, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_7 :
    botB2bb1bba_odBoxOk 10 ⟨63, 71, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_8 :
    botB2bb1bba_odBoxOk 10 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_9 :
    botB2bb1bba_odBoxOk 10 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_10 :
    botB2bb1bba_odBoxOk 10 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_11 :
    botB2bb1bba_odBoxOk 10 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_12 :
    botB2bb1bba_odBoxOk 10 ⟨103, 119, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_13 :
    botB2bb1bba_odBoxOk 10 ⟨119, 135, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_14 :
    botB2bb1bba_odBoxOk 10 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 10
      36 1 11 1 botB2bb1bba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od11_0 :
    botB2bb1bba_odBoxOk 11 ⟨24, 25, 2, 24, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_1 :
    botB2bb1bba_odBoxOk 11 ⟨50, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_2 :
    botB2bb1bba_odBoxOk 11 ⟨51, 52, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_3 :
    botB2bb1bba_odBoxOk 11 ⟨26, 27, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_4 :
    botB2bb1bba_odBoxOk 11 ⟨27, 28, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_5 :
    botB2bb1bba_odBoxOk 11 ⟨28, 29, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_6 :
    botB2bb1bba_odBoxOk 11 ⟨29, 31, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_7 :
    botB2bb1bba_odBoxOk 11 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_8 :
    botB2bb1bba_odBoxOk 11 ⟨33, 35, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_9 :
    botB2bb1bba_odBoxOk 11 ⟨35, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_10 :
    botB2bb1bba_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_11 :
    botB2bb1bba_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_12 :
    botB2bb1bba_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_13 :
    botB2bb1bba_odBoxOk 11 ⟨51, 59, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_14 :
    botB2bb1bba_odBoxOk 11 ⟨59, 67, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_15 :
    botB2bb1bba_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 11
      36 1 12 1 botB2bb1bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od11_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od12_0 :
    botB2bb1bba_odBoxOk 12 ⟨26, 27, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_1 :
    botB2bb1bba_odBoxOk 12 ⟨27, 28, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_2 :
    botB2bb1bba_odBoxOk 12 ⟨28, 29, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_3 :
    botB2bb1bba_odBoxOk 12 ⟨29, 31, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_4 :
    botB2bb1bba_odBoxOk 12 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_5 :
    botB2bb1bba_odBoxOk 12 ⟨33, 35, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_6 :
    botB2bb1bba_odBoxOk 12 ⟨35, 39, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_7 :
    botB2bb1bba_odBoxOk 12 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_8 :
    botB2bb1bba_odBoxOk 12 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_9 :
    botB2bb1bba_odBoxOk 12 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_10 :
    botB2bb1bba_odBoxOk 12 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_11 :
    botB2bb1bba_odBoxOk 12 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_12 :
    botB2bb1bba_odBoxOk 12 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_13 :
    botB2bb1bba_odBoxOk 12 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 12
      36 1 13 1 botB2bb1bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od12_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od13_0 :
    botB2bb1bba_odBoxOk 13 ⟨28, 29, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_1 :
    botB2bb1bba_odBoxOk 13 ⟨58, 59, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_2 :
    botB2bb1bba_odBoxOk 13 ⟨59, 60, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_3 :
    botB2bb1bba_odBoxOk 13 ⟨30, 31, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_4 :
    botB2bb1bba_odBoxOk 13 ⟨31, 32, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_5 :
    botB2bb1bba_odBoxOk 13 ⟨16, 17, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_6 :
    botB2bb1bba_odBoxOk 13 ⟨17, 18, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_7 :
    botB2bb1bba_odBoxOk 13 ⟨18, 19, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_8 :
    botB2bb1bba_odBoxOk 13 ⟨19, 21, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_9 :
    botB2bb1bba_odBoxOk 13 ⟨21, 23, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_10 :
    botB2bb1bba_odBoxOk 13 ⟨23, 25, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_11 :
    botB2bb1bba_odBoxOk 13 ⟨25, 27, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_12 :
    botB2bb1bba_odBoxOk 13 ⟨27, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_13 :
    botB2bb1bba_odBoxOk 13 ⟨31, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_14 :
    botB2bb1bba_odBoxOk 13 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 13
      36 1 14 1 botB2bb1bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od13_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od14_0 :
    botB2bb1bba_odBoxOk 14 ⟨30, 31, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_1 :
    botB2bb1bba_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_2 :
    botB2bb1bba_odBoxOk 14 ⟨32, 33, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_3 :
    botB2bb1bba_odBoxOk 14 ⟨33, 35, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_4 :
    botB2bb1bba_odBoxOk 14 ⟨35, 37, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_5 :
    botB2bb1bba_odBoxOk 14 ⟨37, 39, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_6 :
    botB2bb1bba_odBoxOk 14 ⟨39, 43, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_7 :
    botB2bb1bba_odBoxOk 14 ⟨43, 47, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_8 :
    botB2bb1bba_odBoxOk 14 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_9 :
    botB2bb1bba_odBoxOk 14 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_10 :
    botB2bb1bba_odBoxOk 14 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_11 :
    botB2bb1bba_odBoxOk 14 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_12 :
    botB2bb1bba_odBoxOk 14 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 14
      36 1 15 1 botB2bb1bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od15_0 :
    botB2bb1bba_odBoxOk 15 ⟨32, 33, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_1 :
    botB2bb1bba_odBoxOk 15 ⟨66, 67, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_2 :
    botB2bb1bba_odBoxOk 15 ⟨67, 69, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_3 :
    botB2bb1bba_odBoxOk 15 ⟨69, 71, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_4 :
    botB2bb1bba_odBoxOk 15 ⟨71, 73, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_5 :
    botB2bb1bba_odBoxOk 15 ⟨73, 77, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_6 :
    botB2bb1bba_odBoxOk 15 ⟨77, 81, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_7 :
    botB2bb1bba_odBoxOk 15 ⟨81, 89, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_8 :
    botB2bb1bba_odBoxOk 15 ⟨89, 97, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_9 :
    botB2bb1bba_odBoxOk 15 ⟨97, 105, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_10 :
    botB2bb1bba_odBoxOk 15 ⟨105, 113, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_11 :
    botB2bb1bba_odBoxOk 15 ⟨113, 129, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_12 :
    botB2bb1bba_odBoxOk 15 ⟨129, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 15
      36 1 16 1 botB2bb1bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od16_0 :
    botB2bb1bba_odBoxOk 16 ⟨34, 35, 2, 19, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_1 :
    botB2bb1bba_odBoxOk 16 ⟨35, 36, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_2 :
    botB2bb1bba_odBoxOk 16 ⟨36, 37, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_3 :
    botB2bb1bba_odBoxOk 16 ⟨37, 39, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_4 :
    botB2bb1bba_odBoxOk 16 ⟨39, 41, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_5 :
    botB2bb1bba_odBoxOk 16 ⟨41, 43, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_6 :
    botB2bb1bba_odBoxOk 16 ⟨43, 47, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_7 :
    botB2bb1bba_odBoxOk 16 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_8 :
    botB2bb1bba_odBoxOk 16 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_9 :
    botB2bb1bba_odBoxOk 16 ⟨55, 59, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_10 :
    botB2bb1bba_odBoxOk 16 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_11 :
    botB2bb1bba_odBoxOk 16 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 16
      36 1 17 1 botB2bb1bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od17_0 :
    botB2bb1bba_odBoxOk 17 ⟨36, 37, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_1 :
    botB2bb1bba_odBoxOk 17 ⟨74, 75, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_2 :
    botB2bb1bba_odBoxOk 17 ⟨75, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_3 :
    botB2bb1bba_odBoxOk 17 ⟨77, 79, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_4 :
    botB2bb1bba_odBoxOk 17 ⟨79, 83, 4, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_5 :
    botB2bb1bba_odBoxOk 17 ⟨83, 87, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_6 :
    botB2bb1bba_odBoxOk 17 ⟨87, 91, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_7 :
    botB2bb1bba_odBoxOk 17 ⟨91, 99, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_8 :
    botB2bb1bba_odBoxOk 17 ⟨99, 107, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_9 :
    botB2bb1bba_odBoxOk 17 ⟨107, 115, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_10 :
    botB2bb1bba_odBoxOk 17 ⟨115, 131, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_11 :
    botB2bb1bba_odBoxOk 17 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 17
      36 1 18 1 botB2bb1bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od18_0 :
    botB2bb1bba_odBoxOk 18 ⟨38, 39, 2, 17, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_1 :
    botB2bb1bba_odBoxOk 18 ⟨39, 40, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_2 :
    botB2bb1bba_odBoxOk 18 ⟨40, 41, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_3 :
    botB2bb1bba_odBoxOk 18 ⟨41, 43, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_4 :
    botB2bb1bba_odBoxOk 18 ⟨43, 45, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_5 :
    botB2bb1bba_odBoxOk 18 ⟨45, 47, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_6 :
    botB2bb1bba_odBoxOk 18 ⟨47, 51, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_7 :
    botB2bb1bba_odBoxOk 18 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_8 :
    botB2bb1bba_odBoxOk 18 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_9 :
    botB2bb1bba_odBoxOk 18 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_10 :
    botB2bb1bba_odBoxOk 18 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_11 :
    botB2bb1bba_odBoxOk 18 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 18
      36 1 19 1 botB2bb1bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od19_0 :
    botB2bb1bba_odBoxOk 19 ⟨40, 41, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_1 :
    botB2bb1bba_odBoxOk 19 ⟨82, 83, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_2 :
    botB2bb1bba_odBoxOk 19 ⟨83, 85, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_3 :
    botB2bb1bba_odBoxOk 19 ⟨85, 87, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_4 :
    botB2bb1bba_odBoxOk 19 ⟨87, 91, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_5 :
    botB2bb1bba_odBoxOk 19 ⟨91, 95, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_6 :
    botB2bb1bba_odBoxOk 19 ⟨95, 99, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_7 :
    botB2bb1bba_odBoxOk 19 ⟨99, 107, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_8 :
    botB2bb1bba_odBoxOk 19 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_9 :
    botB2bb1bba_odBoxOk 19 ⟨115, 123, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_10 :
    botB2bb1bba_odBoxOk 19 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_11 :
    botB2bb1bba_odBoxOk 19 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 19
      36 1 20 1 botB2bb1bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od20_0 :
    botB2bb1bba_odBoxOk 20 ⟨42, 43, 2, 15, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_1 :
    botB2bb1bba_odBoxOk 20 ⟨43, 44, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_2 :
    botB2bb1bba_odBoxOk 20 ⟨44, 45, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_3 :
    botB2bb1bba_odBoxOk 20 ⟨45, 47, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_4 :
    botB2bb1bba_odBoxOk 20 ⟨47, 49, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_5 :
    botB2bb1bba_odBoxOk 20 ⟨49, 51, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_6 :
    botB2bb1bba_odBoxOk 20 ⟨51, 55, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_7 :
    botB2bb1bba_odBoxOk 20 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_8 :
    botB2bb1bba_odBoxOk 20 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_9 :
    botB2bb1bba_odBoxOk 20 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_10 :
    botB2bb1bba_odBoxOk 20 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 20
      36 1 21 1 botB2bb1bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od21_0 :
    botB2bb1bba_odBoxOk 21 ⟨44, 45, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_1 :
    botB2bb1bba_odBoxOk 21 ⟨90, 91, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_2 :
    botB2bb1bba_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_3 :
    botB2bb1bba_odBoxOk 21 ⟨93, 95, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_4 :
    botB2bb1bba_odBoxOk 21 ⟨95, 99, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_5 :
    botB2bb1bba_odBoxOk 21 ⟨99, 103, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_6 :
    botB2bb1bba_odBoxOk 21 ⟨103, 111, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_7 :
    botB2bb1bba_odBoxOk 21 ⟨111, 119, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_8 :
    botB2bb1bba_odBoxOk 21 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_9 :
    botB2bb1bba_odBoxOk 21 ⟨127, 143, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_10 :
    botB2bb1bba_odBoxOk 21 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 21
      36 1 22 1 botB2bb1bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od22_0 :
    botB2bb1bba_odBoxOk 22 ⟨46, 47, 2, 13, 12, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_1 :
    botB2bb1bba_odBoxOk 22 ⟨47, 48, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_2 :
    botB2bb1bba_odBoxOk 22 ⟨48, 49, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_3 :
    botB2bb1bba_odBoxOk 22 ⟨49, 51, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_4 :
    botB2bb1bba_odBoxOk 22 ⟨51, 53, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_5 :
    botB2bb1bba_odBoxOk 22 ⟨53, 57, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_6 :
    botB2bb1bba_odBoxOk 22 ⟨57, 61, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_7 :
    botB2bb1bba_odBoxOk 22 ⟨61, 65, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_8 :
    botB2bb1bba_odBoxOk 22 ⟨65, 72, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 22
      36 1 23 1 botB2bb1bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od22_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od23_0 :
    botB2bb1bba_odBoxOk 23 ⟨48, 49, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_1 :
    botB2bb1bba_odBoxOk 23 ⟨98, 99, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_2 :
    botB2bb1bba_odBoxOk 23 ⟨99, 101, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_3 :
    botB2bb1bba_odBoxOk 23 ⟨101, 103, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_4 :
    botB2bb1bba_odBoxOk 23 ⟨103, 107, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_5 :
    botB2bb1bba_odBoxOk 23 ⟨107, 111, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_6 :
    botB2bb1bba_odBoxOk 23 ⟨111, 119, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_7 :
    botB2bb1bba_odBoxOk 23 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_8 :
    botB2bb1bba_odBoxOk 23 ⟨127, 135, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_9 :
    botB2bb1bba_odBoxOk 23 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 23
      36 1 24 1 botB2bb1bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od24_0 :
    botB2bb1bba_odBoxOk 24 ⟨50, 51, 2, 11, 9, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_1 :
    botB2bb1bba_odBoxOk 24 ⟨51, 52, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_2 :
    botB2bb1bba_odBoxOk 24 ⟨26, 27, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_3 :
    botB2bb1bba_odBoxOk 24 ⟨27, 28, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_4 :
    botB2bb1bba_odBoxOk 24 ⟨28, 29, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_5 :
    botB2bb1bba_odBoxOk 24 ⟨29, 31, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_6 :
    botB2bb1bba_odBoxOk 24 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_7 :
    botB2bb1bba_odBoxOk 24 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 24
      36 1 25 1 botB2bb1bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od25_0 :
    botB2bb1bba_odBoxOk 25 ⟨52, 53, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_1 :
    botB2bb1bba_odBoxOk 25 ⟨106, 107, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_2 :
    botB2bb1bba_odBoxOk 25 ⟨107, 109, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_3 :
    botB2bb1bba_odBoxOk 25 ⟨109, 111, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_4 :
    botB2bb1bba_odBoxOk 25 ⟨111, 115, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_5 :
    botB2bb1bba_odBoxOk 25 ⟨115, 119, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_6 :
    botB2bb1bba_odBoxOk 25 ⟨119, 127, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_7 :
    botB2bb1bba_odBoxOk 25 ⟨127, 135, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_8 :
    botB2bb1bba_odBoxOk 25 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 25
      36 1 26 1 botB2bb1bba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od26_0 :
    botB2bb1bba_odBoxOk 26 ⟨54, 55, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_1 :
    botB2bb1bba_odBoxOk 26 ⟨55, 56, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_2 :
    botB2bb1bba_odBoxOk 26 ⟨28, 29, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_3 :
    botB2bb1bba_odBoxOk 26 ⟨29, 30, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_4 :
    botB2bb1bba_odBoxOk 26 ⟨30, 31, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_5 :
    botB2bb1bba_odBoxOk 26 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_6 :
    botB2bb1bba_odBoxOk 26 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 26
      36 1 27 1 botB2bb1bba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od27_0 :
    botB2bb1bba_odBoxOk 27 ⟨56, 57, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_1 :
    botB2bb1bba_odBoxOk 27 ⟨114, 115, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_2 :
    botB2bb1bba_odBoxOk 27 ⟨115, 117, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_3 :
    botB2bb1bba_odBoxOk 27 ⟨117, 121, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_4 :
    botB2bb1bba_odBoxOk 27 ⟨121, 125, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_5 :
    botB2bb1bba_odBoxOk 27 ⟨125, 129, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_6 :
    botB2bb1bba_odBoxOk 27 ⟨129, 137, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_7 :
    botB2bb1bba_odBoxOk 27 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 27
      36 1 28 1 botB2bb1bba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od28_0 :
    botB2bb1bba_odBoxOk 28 ⟨58, 59, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_1 :
    botB2bb1bba_odBoxOk 28 ⟨59, 60, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_2 :
    botB2bb1bba_odBoxOk 28 ⟨30, 31, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_3 :
    botB2bb1bba_odBoxOk 28 ⟨31, 32, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_4 :
    botB2bb1bba_odBoxOk 28 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_5 :
    botB2bb1bba_odBoxOk 28 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 28
      36 1 29 1 botB2bb1bba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od28_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od29_0 :
    botB2bb1bba_odBoxOk 29 ⟨60, 61, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_1 :
    botB2bb1bba_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_2 :
    botB2bb1bba_odBoxOk 29 ⟨62, 63, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_3 :
    botB2bb1bba_odBoxOk 29 ⟨63, 65, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_4 :
    botB2bb1bba_odBoxOk 29 ⟨65, 67, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_5 :
    botB2bb1bba_odBoxOk 29 ⟨67, 71, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_6 :
    botB2bb1bba_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 29
      36 1 30 1 botB2bb1bba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od30_0 :
    botB2bb1bba_odBoxOk 30 ⟨62, 63, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od30_1 :
    botB2bb1bba_odBoxOk 30 ⟨63, 64, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od30_2 :
    botB2bb1bba_odBoxOk 30 ⟨32, 33, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od30_3 :
    botB2bb1bba_odBoxOk 30 ⟨33, 34, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od30_4 :
    botB2bb1bba_odBoxOk 30 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 30
      36 1 31 1 botB2bb1bba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od31_0 :
    botB2bb1bba_odBoxOk 31 ⟨64, 65, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od31_1 :
    botB2bb1bba_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od31_2 :
    botB2bb1bba_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od31_3 :
    botB2bb1bba_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od31_4 :
    botB2bb1bba_odBoxOk 31 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 31
      36 1 32 1 botB2bb1bba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od32_0 :
    botB2bb1bba_odBoxOk 32 ⟨66, 67, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od32_1 :
    botB2bb1bba_odBoxOk 32 ⟨67, 68, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od32_2 :
    botB2bb1bba_odBoxOk 32 ⟨34, 35, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od32_3 :
    botB2bb1bba_odBoxOk 32 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 32
      36 1 33 1 botB2bb1bba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od33_0 :
    botB2bb1bba_odBoxOk 33 ⟨68, 69, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od33_1 :
    botB2bb1bba_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od33_2 :
    botB2bb1bba_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 33
      36 1 34 1 botB2bb1bba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od34_0 :
    botB2bb1bba_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od34_1 :
    botB2bb1bba_odBoxOk 34 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 34
      36 1 35 1 botB2bb1bba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000
      36 1 botB2bb1bba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2bb1bba_od0_ok
  | 1 => exact botB2bb1bba_od1_ok
  | 2 => exact botB2bb1bba_od2_ok
  | 3 => exact botB2bb1bba_od3_ok
  | 4 => exact botB2bb1bba_od4_ok
  | 5 => exact botB2bb1bba_od5_ok
  | 6 => exact botB2bb1bba_od6_ok
  | 7 => exact botB2bb1bba_od7_ok
  | 8 => exact botB2bb1bba_od8_ok
  | 9 => exact botB2bb1bba_od9_ok
  | 10 => exact botB2bb1bba_od10_ok
  | 11 => exact botB2bb1bba_od11_ok
  | 12 => exact botB2bb1bba_od12_ok
  | 13 => exact botB2bb1bba_od13_ok
  | 14 => exact botB2bb1bba_od14_ok
  | 15 => exact botB2bb1bba_od15_ok
  | 16 => exact botB2bb1bba_od16_ok
  | 17 => exact botB2bb1bba_od17_ok
  | 18 => exact botB2bb1bba_od18_ok
  | 19 => exact botB2bb1bba_od19_ok
  | 20 => exact botB2bb1bba_od20_ok
  | 21 => exact botB2bb1bba_od21_ok
  | 22 => exact botB2bb1bba_od22_ok
  | 23 => exact botB2bb1bba_od23_ok
  | 24 => exact botB2bb1bba_od24_ok
  | 25 => exact botB2bb1bba_od25_ok
  | 26 => exact botB2bb1bba_od26_ok
  | 27 => exact botB2bb1bba_od27_ok
  | 28 => exact botB2bb1bba_od28_ok
  | 29 => exact botB2bb1bba_od29_ok
  | 30 => exact botB2bb1bba_od30_ok
  | 31 => exact botB2bb1bba_od31_ok
  | 32 => exact botB2bb1bba_od32_ok
  | 33 => exact botB2bb1bba_od33_ok
  | 34 => exact botB2bb1bba_od34_ok
  | _ + 35 => simp [botB2bb1bba_oddSpins] at hℓ

theorem botB2bb1bba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41360 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (95250 : ℝ) / 80000 ≤ de) (he1 : de ≤ (95625 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2bb1bba_excluded_of_parts
    botB2bb1bba_coneE_ok botB2bb1bba_coneP_ok botB2bb1bba_coneN_ok
    botB2bb1bba_even_ok
    botB2bb1bba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
