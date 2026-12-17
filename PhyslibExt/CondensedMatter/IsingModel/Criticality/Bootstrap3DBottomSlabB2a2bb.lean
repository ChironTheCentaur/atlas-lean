/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.0375, 1.0500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..36]` for `botB2a2bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2bb_od9_0 :
    botB2a2bb_odBoxOk 9 ⟨20, 21, 2, 28, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_1 :
    botB2a2bb_odBoxOk 9 ⟨42, 43, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_2 :
    botB2a2bb_odBoxOk 9 ⟨43, 45, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_3 :
    botB2a2bb_odBoxOk 9 ⟨45, 47, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_4 :
    botB2a2bb_odBoxOk 9 ⟨47, 51, 4, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_5 :
    botB2a2bb_odBoxOk 9 ⟨51, 55, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_6 :
    botB2a2bb_odBoxOk 9 ⟨55, 59, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_7 :
    botB2a2bb_odBoxOk 9 ⟨59, 63, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_8 :
    botB2a2bb_odBoxOk 9 ⟨63, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_9 :
    botB2a2bb_odBoxOk 9 ⟨71, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_10 :
    botB2a2bb_odBoxOk 9 ⟨79, 87, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_11 :
    botB2a2bb_odBoxOk 9 ⟨87, 95, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_12 :
    botB2a2bb_odBoxOk 9 ⟨95, 103, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_13 :
    botB2a2bb_odBoxOk 9 ⟨103, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_14 :
    botB2a2bb_odBoxOk 9 ⟨119, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_15 :
    botB2a2bb_odBoxOk 9 ⟨135, 151, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_16 :
    botB2a2bb_odBoxOk 9 ⟨151, 152, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 9
      38 1 10 1 botB2a2bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od9_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od10_0 :
    botB2a2bb_odBoxOk 10 ⟨22, 23, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_1 :
    botB2a2bb_odBoxOk 10 ⟨23, 24, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_2 :
    botB2a2bb_odBoxOk 10 ⟨24, 25, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_3 :
    botB2a2bb_odBoxOk 10 ⟨25, 27, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_4 :
    botB2a2bb_odBoxOk 10 ⟨27, 29, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_5 :
    botB2a2bb_odBoxOk 10 ⟨29, 31, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_6 :
    botB2a2bb_odBoxOk 10 ⟨31, 33, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_7 :
    botB2a2bb_odBoxOk 10 ⟨33, 37, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_8 :
    botB2a2bb_odBoxOk 10 ⟨37, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_9 :
    botB2a2bb_odBoxOk 10 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_10 :
    botB2a2bb_odBoxOk 10 ⟨45, 49, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_11 :
    botB2a2bb_odBoxOk 10 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_12 :
    botB2a2bb_odBoxOk 10 ⟨53, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_13 :
    botB2a2bb_odBoxOk 10 ⟨61, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_14 :
    botB2a2bb_odBoxOk 10 ⟨69, 76, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 10
      38 1 11 1 botB2a2bb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od11_0 :
    botB2a2bb_odBoxOk 11 ⟨24, 25, 2, 26, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_1 :
    botB2a2bb_odBoxOk 11 ⟨50, 51, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_2 :
    botB2a2bb_odBoxOk 11 ⟨51, 53, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_3 :
    botB2a2bb_odBoxOk 11 ⟨53, 55, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_4 :
    botB2a2bb_odBoxOk 11 ⟨55, 59, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_5 :
    botB2a2bb_odBoxOk 11 ⟨59, 63, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_6 :
    botB2a2bb_odBoxOk 11 ⟨63, 67, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_7 :
    botB2a2bb_odBoxOk 11 ⟨67, 75, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_8 :
    botB2a2bb_odBoxOk 11 ⟨75, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_9 :
    botB2a2bb_odBoxOk 11 ⟨83, 91, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_10 :
    botB2a2bb_odBoxOk 11 ⟨91, 99, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_11 :
    botB2a2bb_odBoxOk 11 ⟨99, 107, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_12 :
    botB2a2bb_odBoxOk 11 ⟨107, 123, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_13 :
    botB2a2bb_odBoxOk 11 ⟨123, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_14 :
    botB2a2bb_odBoxOk 11 ⟨139, 152, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 11
      38 1 12 1 botB2a2bb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od11_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od12_0 :
    botB2a2bb_odBoxOk 12 ⟨26, 27, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_1 :
    botB2a2bb_odBoxOk 12 ⟨27, 28, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_2 :
    botB2a2bb_odBoxOk 12 ⟨28, 29, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_3 :
    botB2a2bb_odBoxOk 12 ⟨29, 31, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_4 :
    botB2a2bb_odBoxOk 12 ⟨31, 33, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_5 :
    botB2a2bb_odBoxOk 12 ⟨33, 35, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_6 :
    botB2a2bb_odBoxOk 12 ⟨35, 37, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_7 :
    botB2a2bb_odBoxOk 12 ⟨37, 41, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_8 :
    botB2a2bb_odBoxOk 12 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_9 :
    botB2a2bb_odBoxOk 12 ⟨45, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_10 :
    botB2a2bb_odBoxOk 12 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_11 :
    botB2a2bb_odBoxOk 12 ⟨53, 57, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_12 :
    botB2a2bb_odBoxOk 12 ⟨57, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_13 :
    botB2a2bb_odBoxOk 12 ⟨65, 73, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_14 :
    botB2a2bb_odBoxOk 12 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 12
      38 1 13 1 botB2a2bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od13_0 :
    botB2a2bb_odBoxOk 13 ⟨28, 29, 2, 24, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_1 :
    botB2a2bb_odBoxOk 13 ⟨29, 30, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_2 :
    botB2a2bb_odBoxOk 13 ⟨30, 31, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_3 :
    botB2a2bb_odBoxOk 13 ⟨31, 33, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_4 :
    botB2a2bb_odBoxOk 13 ⟨33, 35, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_5 :
    botB2a2bb_odBoxOk 13 ⟨35, 37, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_6 :
    botB2a2bb_odBoxOk 13 ⟨37, 41, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_7 :
    botB2a2bb_odBoxOk 13 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_8 :
    botB2a2bb_odBoxOk 13 ⟨45, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_9 :
    botB2a2bb_odBoxOk 13 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_10 :
    botB2a2bb_odBoxOk 13 ⟨53, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_11 :
    botB2a2bb_odBoxOk 13 ⟨61, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_12 :
    botB2a2bb_odBoxOk 13 ⟨69, 76, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 13
      38 1 14 1 botB2a2bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od13_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od14_0 :
    botB2a2bb_odBoxOk 14 ⟨30, 31, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_1 :
    botB2a2bb_odBoxOk 14 ⟨31, 32, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_2 :
    botB2a2bb_odBoxOk 14 ⟨16, 17, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_3 :
    botB2a2bb_odBoxOk 14 ⟨17, 18, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_4 :
    botB2a2bb_odBoxOk 14 ⟨18, 19, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_5 :
    botB2a2bb_odBoxOk 14 ⟨19, 20, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_6 :
    botB2a2bb_odBoxOk 14 ⟨20, 22, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_7 :
    botB2a2bb_odBoxOk 14 ⟨22, 24, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_8 :
    botB2a2bb_odBoxOk 14 ⟨24, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_9 :
    botB2a2bb_odBoxOk 14 ⟨26, 28, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_10 :
    botB2a2bb_odBoxOk 14 ⟨28, 30, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_11 :
    botB2a2bb_odBoxOk 14 ⟨30, 34, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_12 :
    botB2a2bb_odBoxOk 14 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 14
      38 1 15 1 botB2a2bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od15_0 :
    botB2a2bb_odBoxOk 15 ⟨32, 33, 2, 22, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_1 :
    botB2a2bb_odBoxOk 15 ⟨33, 34, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_2 :
    botB2a2bb_odBoxOk 15 ⟨34, 35, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_3 :
    botB2a2bb_odBoxOk 15 ⟨35, 37, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_4 :
    botB2a2bb_odBoxOk 15 ⟨37, 39, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_5 :
    botB2a2bb_odBoxOk 15 ⟨39, 41, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_6 :
    botB2a2bb_odBoxOk 15 ⟨41, 45, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_7 :
    botB2a2bb_odBoxOk 15 ⟨45, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_8 :
    botB2a2bb_odBoxOk 15 ⟨49, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_9 :
    botB2a2bb_odBoxOk 15 ⟨53, 57, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_10 :
    botB2a2bb_odBoxOk 15 ⟨57, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_11 :
    botB2a2bb_odBoxOk 15 ⟨65, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_12 :
    botB2a2bb_odBoxOk 15 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 15
      38 1 16 1 botB2a2bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od16_0 :
    botB2a2bb_odBoxOk 16 ⟨34, 35, 2, 21, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_1 :
    botB2a2bb_odBoxOk 16 ⟨35, 36, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_2 :
    botB2a2bb_odBoxOk 16 ⟨18, 19, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_3 :
    botB2a2bb_odBoxOk 16 ⟨19, 20, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_4 :
    botB2a2bb_odBoxOk 16 ⟨20, 21, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_5 :
    botB2a2bb_odBoxOk 16 ⟨21, 23, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_6 :
    botB2a2bb_odBoxOk 16 ⟨23, 25, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_7 :
    botB2a2bb_odBoxOk 16 ⟨25, 27, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_8 :
    botB2a2bb_odBoxOk 16 ⟨27, 29, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_9 :
    botB2a2bb_odBoxOk 16 ⟨29, 31, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_10 :
    botB2a2bb_odBoxOk 16 ⟨31, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_11 :
    botB2a2bb_odBoxOk 16 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 16
      38 1 17 1 botB2a2bb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od17_0 :
    botB2a2bb_odBoxOk 17 ⟨36, 37, 2, 20, 10, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_1 :
    botB2a2bb_odBoxOk 17 ⟨37, 38, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_2 :
    botB2a2bb_odBoxOk 17 ⟨38, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_3 :
    botB2a2bb_odBoxOk 17 ⟨39, 41, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_4 :
    botB2a2bb_odBoxOk 17 ⟨41, 43, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_5 :
    botB2a2bb_odBoxOk 17 ⟨43, 45, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_6 :
    botB2a2bb_odBoxOk 17 ⟨45, 49, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_7 :
    botB2a2bb_odBoxOk 17 ⟨49, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_8 :
    botB2a2bb_odBoxOk 17 ⟨53, 57, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_9 :
    botB2a2bb_odBoxOk 17 ⟨57, 61, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_10 :
    botB2a2bb_odBoxOk 17 ⟨61, 69, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_11 :
    botB2a2bb_odBoxOk 17 ⟨69, 76, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 17
      38 1 18 1 botB2a2bb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od18_0 :
    botB2a2bb_odBoxOk 18 ⟨38, 39, 2, 19, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_1 :
    botB2a2bb_odBoxOk 18 ⟨39, 40, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_2 :
    botB2a2bb_odBoxOk 18 ⟨20, 21, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_3 :
    botB2a2bb_odBoxOk 18 ⟨21, 22, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_4 :
    botB2a2bb_odBoxOk 18 ⟨22, 23, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_5 :
    botB2a2bb_odBoxOk 18 ⟨23, 25, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_6 :
    botB2a2bb_odBoxOk 18 ⟨25, 27, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_7 :
    botB2a2bb_odBoxOk 18 ⟨27, 29, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_8 :
    botB2a2bb_odBoxOk 18 ⟨29, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_9 :
    botB2a2bb_odBoxOk 18 ⟨31, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_10 :
    botB2a2bb_odBoxOk 18 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 18
      38 1 19 1 botB2a2bb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od18_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od19_0 :
    botB2a2bb_odBoxOk 19 ⟨40, 41, 2, 18, 9, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_1 :
    botB2a2bb_odBoxOk 19 ⟨41, 42, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_2 :
    botB2a2bb_odBoxOk 19 ⟨21, 22, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_3 :
    botB2a2bb_odBoxOk 19 ⟨22, 23, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_4 :
    botB2a2bb_odBoxOk 19 ⟨23, 24, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_5 :
    botB2a2bb_odBoxOk 19 ⟨24, 26, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_6 :
    botB2a2bb_odBoxOk 19 ⟨26, 28, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_7 :
    botB2a2bb_odBoxOk 19 ⟨28, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_8 :
    botB2a2bb_odBoxOk 19 ⟨30, 32, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_9 :
    botB2a2bb_odBoxOk 19 ⟨32, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_10 :
    botB2a2bb_odBoxOk 19 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 19
      38 1 20 1 botB2a2bb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od19_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od20_0 :
    botB2a2bb_odBoxOk 20 ⟨42, 43, 2, 17, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_1 :
    botB2a2bb_odBoxOk 20 ⟨43, 44, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_2 :
    botB2a2bb_odBoxOk 20 ⟨22, 23, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_3 :
    botB2a2bb_odBoxOk 20 ⟨23, 24, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_4 :
    botB2a2bb_odBoxOk 20 ⟨24, 25, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_5 :
    botB2a2bb_odBoxOk 20 ⟨25, 27, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_6 :
    botB2a2bb_odBoxOk 20 ⟨27, 29, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_7 :
    botB2a2bb_odBoxOk 20 ⟨29, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_8 :
    botB2a2bb_odBoxOk 20 ⟨31, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_9 :
    botB2a2bb_odBoxOk 20 ⟨33, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_10 :
    botB2a2bb_odBoxOk 20 ⟨37, 38, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 20
      38 1 21 1 botB2a2bb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od21_0 :
    botB2a2bb_odBoxOk 21 ⟨44, 45, 2, 16, 10, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_1 :
    botB2a2bb_odBoxOk 21 ⟨45, 46, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_2 :
    botB2a2bb_odBoxOk 21 ⟨23, 24, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_3 :
    botB2a2bb_odBoxOk 21 ⟨24, 25, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_4 :
    botB2a2bb_odBoxOk 21 ⟨25, 26, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_5 :
    botB2a2bb_odBoxOk 21 ⟨26, 28, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_6 :
    botB2a2bb_odBoxOk 21 ⟨28, 30, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_7 :
    botB2a2bb_odBoxOk 21 ⟨30, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_8 :
    botB2a2bb_odBoxOk 21 ⟨32, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_9 :
    botB2a2bb_odBoxOk 21 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 21
      38 1 22 1 botB2a2bb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od21_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od22_0 :
    botB2a2bb_odBoxOk 22 ⟨46, 47, 2, 15, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_1 :
    botB2a2bb_odBoxOk 22 ⟨47, 48, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_2 :
    botB2a2bb_odBoxOk 22 ⟨24, 25, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_3 :
    botB2a2bb_odBoxOk 22 ⟨25, 26, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_4 :
    botB2a2bb_odBoxOk 22 ⟨26, 27, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_5 :
    botB2a2bb_odBoxOk 22 ⟨27, 29, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_6 :
    botB2a2bb_odBoxOk 22 ⟨29, 31, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_7 :
    botB2a2bb_odBoxOk 22 ⟨31, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_8 :
    botB2a2bb_odBoxOk 22 ⟨33, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_9 :
    botB2a2bb_odBoxOk 22 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 22
      38 1 23 1 botB2a2bb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od22_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od23_0 :
    botB2a2bb_odBoxOk 23 ⟨48, 49, 2, 14, 11, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_1 :
    botB2a2bb_odBoxOk 23 ⟨49, 50, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_2 :
    botB2a2bb_odBoxOk 23 ⟨25, 26, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_3 :
    botB2a2bb_odBoxOk 23 ⟨26, 27, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_4 :
    botB2a2bb_odBoxOk 23 ⟨27, 28, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_5 :
    botB2a2bb_odBoxOk 23 ⟨28, 30, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_6 :
    botB2a2bb_odBoxOk 23 ⟨30, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_7 :
    botB2a2bb_odBoxOk 23 ⟨32, 34, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_8 :
    botB2a2bb_odBoxOk 23 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 23
      38 1 24 1 botB2a2bb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od24_0 :
    botB2a2bb_odBoxOk 24 ⟨50, 51, 2, 13, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_1 :
    botB2a2bb_odBoxOk 24 ⟨51, 52, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_2 :
    botB2a2bb_odBoxOk 24 ⟨26, 27, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_3 :
    botB2a2bb_odBoxOk 24 ⟨27, 28, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_4 :
    botB2a2bb_odBoxOk 24 ⟨28, 29, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_5 :
    botB2a2bb_odBoxOk 24 ⟨29, 31, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_6 :
    botB2a2bb_odBoxOk 24 ⟨31, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_7 :
    botB2a2bb_odBoxOk 24 ⟨33, 35, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_8 :
    botB2a2bb_odBoxOk 24 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 24
      38 1 25 1 botB2a2bb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od24_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od25_0 :
    botB2a2bb_odBoxOk 25 ⟨52, 53, 2, 12, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_1 :
    botB2a2bb_odBoxOk 25 ⟨53, 54, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_2 :
    botB2a2bb_odBoxOk 25 ⟨27, 28, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_3 :
    botB2a2bb_odBoxOk 25 ⟨28, 29, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_4 :
    botB2a2bb_odBoxOk 25 ⟨29, 30, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_5 :
    botB2a2bb_odBoxOk 25 ⟨30, 32, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_6 :
    botB2a2bb_odBoxOk 25 ⟨32, 34, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_7 :
    botB2a2bb_odBoxOk 25 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_8 :
    botB2a2bb_odBoxOk 25 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 25
      38 1 26 1 botB2a2bb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od26_0 :
    botB2a2bb_odBoxOk 26 ⟨54, 55, 2, 11, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_1 :
    botB2a2bb_odBoxOk 26 ⟨55, 56, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_2 :
    botB2a2bb_odBoxOk 26 ⟨28, 29, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_3 :
    botB2a2bb_odBoxOk 26 ⟨29, 30, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_4 :
    botB2a2bb_odBoxOk 26 ⟨30, 32, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_5 :
    botB2a2bb_odBoxOk 26 ⟨32, 34, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_6 :
    botB2a2bb_odBoxOk 26 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_7 :
    botB2a2bb_odBoxOk 26 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 26
      38 1 27 1 botB2a2bb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od26_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od27_0 :
    botB2a2bb_odBoxOk 27 ⟨56, 57, 2, 10, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_1 :
    botB2a2bb_odBoxOk 27 ⟨57, 58, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_2 :
    botB2a2bb_odBoxOk 27 ⟨29, 30, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_3 :
    botB2a2bb_odBoxOk 27 ⟨30, 31, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_4 :
    botB2a2bb_odBoxOk 27 ⟨31, 32, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_5 :
    botB2a2bb_odBoxOk 27 ⟨32, 34, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_6 :
    botB2a2bb_odBoxOk 27 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_7 :
    botB2a2bb_odBoxOk 27 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 27
      38 1 28 1 botB2a2bb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od28_0 :
    botB2a2bb_odBoxOk 28 ⟨58, 59, 2, 9, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_1 :
    botB2a2bb_odBoxOk 28 ⟨59, 60, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_2 :
    botB2a2bb_odBoxOk 28 ⟨30, 31, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_3 :
    botB2a2bb_odBoxOk 28 ⟨31, 32, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_4 :
    botB2a2bb_odBoxOk 28 ⟨32, 34, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_5 :
    botB2a2bb_odBoxOk 28 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_6 :
    botB2a2bb_odBoxOk 28 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 28
      38 1 29 1 botB2a2bb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od28_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od29_0 :
    botB2a2bb_odBoxOk 29 ⟨60, 61, 2, 8, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_1 :
    botB2a2bb_odBoxOk 29 ⟨61, 62, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_2 :
    botB2a2bb_odBoxOk 29 ⟨31, 32, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_3 :
    botB2a2bb_odBoxOk 29 ⟨32, 33, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_4 :
    botB2a2bb_odBoxOk 29 ⟨33, 35, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_5 :
    botB2a2bb_odBoxOk 29 ⟨70, 73, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_6 :
    botB2a2bb_odBoxOk 29 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 29
      38 1 30 1 botB2a2bb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od30_0 :
    botB2a2bb_odBoxOk 30 ⟨62, 63, 2, 7, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_1 :
    botB2a2bb_odBoxOk 30 ⟨63, 64, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_2 :
    botB2a2bb_odBoxOk 30 ⟨32, 33, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_3 :
    botB2a2bb_odBoxOk 30 ⟨33, 34, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_4 :
    botB2a2bb_odBoxOk 30 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_5 :
    botB2a2bb_odBoxOk 30 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 30
      38 1 31 1 botB2a2bb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od30_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od31_0 :
    botB2a2bb_odBoxOk 31 ⟨64, 65, 2, 6, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_1 :
    botB2a2bb_odBoxOk 31 ⟨65, 66, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_2 :
    botB2a2bb_odBoxOk 31 ⟨33, 34, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_3 :
    botB2a2bb_odBoxOk 31 ⟨34, 35, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_4 :
    botB2a2bb_odBoxOk 31 ⟨35, 37, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_5 :
    botB2a2bb_odBoxOk 31 ⟨37, 38, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 31
      38 1 32 1 botB2a2bb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od32_0 :
    botB2a2bb_odBoxOk 32 ⟨66, 67, 2, 5, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od32_1 :
    botB2a2bb_odBoxOk 32 ⟨67, 68, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od32_2 :
    botB2a2bb_odBoxOk 32 ⟨34, 35, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od32_3 :
    botB2a2bb_odBoxOk 32 ⟨35, 37, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od32_4 :
    botB2a2bb_odBoxOk 32 ⟨37, 38, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 32
      38 1 33 1 botB2a2bb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od32_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od33_0 :
    botB2a2bb_odBoxOk 33 ⟨68, 69, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od33_1 :
    botB2a2bb_odBoxOk 33 ⟨69, 70, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od33_2 :
    botB2a2bb_odBoxOk 33 ⟨35, 36, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od33_3 :
    botB2a2bb_odBoxOk 33 ⟨36, 38, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 33
      38 1 34 1 botB2a2bb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od33_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od34_0 :
    botB2a2bb_odBoxOk 34 ⟨70, 71, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od34_1 :
    botB2a2bb_odBoxOk 34 ⟨71, 72, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od34_2 :
    botB2a2bb_odBoxOk 34 ⟨36, 37, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od34_3 :
    botB2a2bb_odBoxOk 34 ⟨37, 38, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 34
      38 1 35 1 botB2a2bb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od34_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od35_0 :
    botB2a2bb_odBoxOk 35 ⟨72, 73, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od35_1 :
    botB2a2bb_odBoxOk 35 ⟨73, 74, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od35_2 :
    botB2a2bb_odBoxOk 35 ⟨37, 38, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 35
      38 1 36 1 botB2a2bb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od35_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_od36_0 :
    botB2a2bb_odBoxOk 36 ⟨74, 75, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od36_1 :
    botB2a2bb_odBoxOk 36 ⟨75, 76, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2bb_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000 36
      38 1 37 1 botB2a2bb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_od36_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2bb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2a2bb_pPos botB2a2bb_pNeg
      botB2a2bb_pPosCol botB2a2bb_pNegCol 5170 5184 10375 10500 10000
      38 1 botB2a2bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2a2bb_od0_ok
  | 1 => exact botB2a2bb_od1_ok
  | 2 => exact botB2a2bb_od2_ok
  | 3 => exact botB2a2bb_od3_ok
  | 4 => exact botB2a2bb_od4_ok
  | 5 => exact botB2a2bb_od5_ok
  | 6 => exact botB2a2bb_od6_ok
  | 7 => exact botB2a2bb_od7_ok
  | 8 => exact botB2a2bb_od8_ok
  | 9 => exact botB2a2bb_od9_ok
  | 10 => exact botB2a2bb_od10_ok
  | 11 => exact botB2a2bb_od11_ok
  | 12 => exact botB2a2bb_od12_ok
  | 13 => exact botB2a2bb_od13_ok
  | 14 => exact botB2a2bb_od14_ok
  | 15 => exact botB2a2bb_od15_ok
  | 16 => exact botB2a2bb_od16_ok
  | 17 => exact botB2a2bb_od17_ok
  | 18 => exact botB2a2bb_od18_ok
  | 19 => exact botB2a2bb_od19_ok
  | 20 => exact botB2a2bb_od20_ok
  | 21 => exact botB2a2bb_od21_ok
  | 22 => exact botB2a2bb_od22_ok
  | 23 => exact botB2a2bb_od23_ok
  | 24 => exact botB2a2bb_od24_ok
  | 25 => exact botB2a2bb_od25_ok
  | 26 => exact botB2a2bb_od26_ok
  | 27 => exact botB2a2bb_od27_ok
  | 28 => exact botB2a2bb_od28_ok
  | 29 => exact botB2a2bb_od29_ok
  | 30 => exact botB2a2bb_od30_ok
  | 31 => exact botB2a2bb_od31_ok
  | 32 => exact botB2a2bb_od32_ok
  | 33 => exact botB2a2bb_od33_ok
  | 34 => exact botB2a2bb_od34_ok
  | 35 => exact botB2a2bb_od35_ok
  | 36 => exact botB2a2bb_od36_ok
  | _ + 37 => simp [botB2a2bb_oddSpins] at hℓ

theorem botB2a2bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5170 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5184 : ℝ) / 10000)
    (he0 : (10375 : ℝ) / 10000 ≤ de) (he1 : de ≤ (10500 : ℝ) / 10000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2a2bb_excluded_of_parts
    botB2a2bb_coneE_ok botB2a2bb_coneP_ok botB2a2bb_coneN_ok
    botB2a2bb_even_ok
    botB2a2bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
