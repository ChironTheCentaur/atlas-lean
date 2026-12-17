/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaOdd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..38]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbba_od8_0 :
    botB2bb1bbba_odBoxOk 8 ⟨18, 19, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_1 :
    botB2bb1bbba_odBoxOk 8 ⟨38, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_2 :
    botB2bb1bbba_odBoxOk 8 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_3 :
    botB2bb1bbba_odBoxOk 8 ⟨41, 43, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_4 :
    botB2bb1bbba_odBoxOk 8 ⟨43, 47, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_5 :
    botB2bb1bbba_odBoxOk 8 ⟨47, 51, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_6 :
    botB2bb1bbba_odBoxOk 8 ⟨51, 55, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_7 :
    botB2bb1bbba_odBoxOk 8 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_8 :
    botB2bb1bbba_odBoxOk 8 ⟨59, 67, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_9 :
    botB2bb1bbba_odBoxOk 8 ⟨67, 75, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_10 :
    botB2bb1bbba_odBoxOk 8 ⟨75, 83, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_11 :
    botB2bb1bbba_odBoxOk 8 ⟨83, 91, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_12 :
    botB2bb1bbba_odBoxOk 8 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_13 :
    botB2bb1bbba_odBoxOk 8 ⟨99, 115, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_14 :
    botB2bb1bbba_odBoxOk 8 ⟨115, 131, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_15 :
    botB2bb1bbba_odBoxOk 8 ⟨131, 147, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_16 :
    botB2bb1bbba_odBoxOk 8 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 8
      40 1 9 1 botB2bb1bbba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od8_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od9_0 :
    botB2bb1bbba_odBoxOk 9 ⟨40, 41, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_1 :
    botB2bb1bbba_odBoxOk 9 ⟨41, 42, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_2 :
    botB2bb1bbba_odBoxOk 9 ⟨42, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_3 :
    botB2bb1bbba_odBoxOk 9 ⟨43, 44, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_4 :
    botB2bb1bbba_odBoxOk 9 ⟨44, 45, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_5 :
    botB2bb1bbba_odBoxOk 9 ⟨45, 47, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_6 :
    botB2bb1bbba_odBoxOk 9 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_7 :
    botB2bb1bbba_odBoxOk 9 ⟨49, 53, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_8 :
    botB2bb1bbba_odBoxOk 9 ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_9 :
    botB2bb1bbba_odBoxOk 9 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_10 :
    botB2bb1bbba_odBoxOk 9 ⟨61, 69, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_11 :
    botB2bb1bbba_odBoxOk 9 ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_12 :
    botB2bb1bbba_odBoxOk 9 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_13 :
    botB2bb1bbba_odBoxOk 9 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_14 :
    botB2bb1bbba_odBoxOk 9 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_15 :
    botB2bb1bbba_odBoxOk 9 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_16 :
    botB2bb1bbba_odBoxOk 9 ⟨117, 133, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_17 :
    botB2bb1bbba_odBoxOk 9 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_18 :
    botB2bb1bbba_odBoxOk 9 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 9
      40 1 10 1 botB2bb1bbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od9_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od10_0 :
    botB2bb1bbba_odBoxOk 10 ⟨22, 23, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_1 :
    botB2bb1bbba_odBoxOk 10 ⟨46, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_2 :
    botB2bb1bbba_odBoxOk 10 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_3 :
    botB2bb1bbba_odBoxOk 10 ⟨49, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_4 :
    botB2bb1bbba_odBoxOk 10 ⟨51, 55, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_5 :
    botB2bb1bbba_odBoxOk 10 ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_6 :
    botB2bb1bbba_odBoxOk 10 ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_7 :
    botB2bb1bbba_odBoxOk 10 ⟨63, 71, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_8 :
    botB2bb1bbba_odBoxOk 10 ⟨71, 79, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_9 :
    botB2bb1bbba_odBoxOk 10 ⟨79, 87, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_10 :
    botB2bb1bbba_odBoxOk 10 ⟨87, 95, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_11 :
    botB2bb1bbba_odBoxOk 10 ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_12 :
    botB2bb1bbba_odBoxOk 10 ⟨103, 119, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_13 :
    botB2bb1bbba_odBoxOk 10 ⟨119, 135, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_14 :
    botB2bb1bbba_odBoxOk 10 ⟨135, 151, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_15 :
    botB2bb1bbba_odBoxOk 10 ⟨151, 160, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 10
      40 1 11 1 botB2bb1bbba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od10_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od11_0 :
    botB2bb1bbba_odBoxOk 11 ⟨24, 25, 2, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_1 :
    botB2bb1bbba_odBoxOk 11 ⟨50, 51, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_2 :
    botB2bb1bbba_odBoxOk 11 ⟨51, 52, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_3 :
    botB2bb1bbba_odBoxOk 11 ⟨26, 27, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_4 :
    botB2bb1bbba_odBoxOk 11 ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_5 :
    botB2bb1bbba_odBoxOk 11 ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_6 :
    botB2bb1bbba_odBoxOk 11 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_7 :
    botB2bb1bbba_odBoxOk 11 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_8 :
    botB2bb1bbba_odBoxOk 11 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_9 :
    botB2bb1bbba_odBoxOk 11 ⟨35, 39, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_10 :
    botB2bb1bbba_odBoxOk 11 ⟨39, 43, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_11 :
    botB2bb1bbba_odBoxOk 11 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_12 :
    botB2bb1bbba_odBoxOk 11 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_13 :
    botB2bb1bbba_odBoxOk 11 ⟨51, 59, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_14 :
    botB2bb1bbba_odBoxOk 11 ⟨59, 67, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_15 :
    botB2bb1bbba_odBoxOk 11 ⟨67, 75, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_16 :
    botB2bb1bbba_odBoxOk 11 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 11
      40 1 12 1 botB2bb1bbba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od11_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od12_0 :
    botB2bb1bbba_odBoxOk 12 ⟨26, 27, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_1 :
    botB2bb1bbba_odBoxOk 12 ⟨27, 28, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_2 :
    botB2bb1bbba_odBoxOk 12 ⟨28, 29, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_3 :
    botB2bb1bbba_odBoxOk 12 ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_4 :
    botB2bb1bbba_odBoxOk 12 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_5 :
    botB2bb1bbba_odBoxOk 12 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_6 :
    botB2bb1bbba_odBoxOk 12 ⟨35, 39, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_7 :
    botB2bb1bbba_odBoxOk 12 ⟨39, 43, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_8 :
    botB2bb1bbba_odBoxOk 12 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_9 :
    botB2bb1bbba_odBoxOk 12 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_10 :
    botB2bb1bbba_odBoxOk 12 ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_11 :
    botB2bb1bbba_odBoxOk 12 ⟨55, 63, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_12 :
    botB2bb1bbba_odBoxOk 12 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_13 :
    botB2bb1bbba_odBoxOk 12 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_14 :
    botB2bb1bbba_odBoxOk 12 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 12
      40 1 13 1 botB2bb1bbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od13_0 :
    botB2bb1bbba_odBoxOk 13 ⟨28, 29, 2, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_1 :
    botB2bb1bbba_odBoxOk 13 ⟨58, 59, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_2 :
    botB2bb1bbba_odBoxOk 13 ⟨59, 60, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_3 :
    botB2bb1bbba_odBoxOk 13 ⟨30, 31, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_4 :
    botB2bb1bbba_odBoxOk 13 ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_5 :
    botB2bb1bbba_odBoxOk 13 ⟨16, 17, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_6 :
    botB2bb1bbba_odBoxOk 13 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_7 :
    botB2bb1bbba_odBoxOk 13 ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_8 :
    botB2bb1bbba_odBoxOk 13 ⟨19, 21, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_9 :
    botB2bb1bbba_odBoxOk 13 ⟨21, 23, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_10 :
    botB2bb1bbba_odBoxOk 13 ⟨23, 25, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_11 :
    botB2bb1bbba_odBoxOk 13 ⟨25, 27, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_12 :
    botB2bb1bbba_odBoxOk 13 ⟨27, 31, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_13 :
    botB2bb1bbba_odBoxOk 13 ⟨31, 35, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_14 :
    botB2bb1bbba_odBoxOk 13 ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_15 :
    botB2bb1bbba_odBoxOk 13 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 13
      40 1 14 1 botB2bb1bbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od13_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od14_0 :
    botB2bb1bbba_odBoxOk 14 ⟨30, 31, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_1 :
    botB2bb1bbba_odBoxOk 14 ⟨31, 32, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_2 :
    botB2bb1bbba_odBoxOk 14 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_3 :
    botB2bb1bbba_odBoxOk 14 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_4 :
    botB2bb1bbba_odBoxOk 14 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_5 :
    botB2bb1bbba_odBoxOk 14 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_6 :
    botB2bb1bbba_odBoxOk 14 ⟨39, 43, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_7 :
    botB2bb1bbba_odBoxOk 14 ⟨43, 47, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_8 :
    botB2bb1bbba_odBoxOk 14 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_9 :
    botB2bb1bbba_odBoxOk 14 ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_10 :
    botB2bb1bbba_odBoxOk 14 ⟨55, 63, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_11 :
    botB2bb1bbba_odBoxOk 14 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_12 :
    botB2bb1bbba_odBoxOk 14 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_13 :
    botB2bb1bbba_odBoxOk 14 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 14
      40 1 15 1 botB2bb1bbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od14_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od15_0 :
    botB2bb1bbba_odBoxOk 15 ⟨32, 33, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_1 :
    botB2bb1bbba_odBoxOk 15 ⟨66, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_2 :
    botB2bb1bbba_odBoxOk 15 ⟨67, 69, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_3 :
    botB2bb1bbba_odBoxOk 15 ⟨69, 71, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_4 :
    botB2bb1bbba_odBoxOk 15 ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_5 :
    botB2bb1bbba_odBoxOk 15 ⟨73, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_6 :
    botB2bb1bbba_odBoxOk 15 ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_7 :
    botB2bb1bbba_odBoxOk 15 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_8 :
    botB2bb1bbba_odBoxOk 15 ⟨89, 97, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_9 :
    botB2bb1bbba_odBoxOk 15 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_10 :
    botB2bb1bbba_odBoxOk 15 ⟨105, 113, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_11 :
    botB2bb1bbba_odBoxOk 15 ⟨113, 129, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_12 :
    botB2bb1bbba_odBoxOk 15 ⟨129, 145, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_13 :
    botB2bb1bbba_odBoxOk 15 ⟨145, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 15
      40 1 16 1 botB2bb1bbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od16_0 :
    botB2bb1bbba_odBoxOk 16 ⟨34, 35, 2, 23, 8, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_1 :
    botB2bb1bbba_odBoxOk 16 ⟨35, 36, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_2 :
    botB2bb1bbba_odBoxOk 16 ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_3 :
    botB2bb1bbba_odBoxOk 16 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_4 :
    botB2bb1bbba_odBoxOk 16 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_5 :
    botB2bb1bbba_odBoxOk 16 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_6 :
    botB2bb1bbba_odBoxOk 16 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_7 :
    botB2bb1bbba_odBoxOk 16 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_8 :
    botB2bb1bbba_odBoxOk 16 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_9 :
    botB2bb1bbba_odBoxOk 16 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_10 :
    botB2bb1bbba_odBoxOk 16 ⟨59, 67, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_11 :
    botB2bb1bbba_odBoxOk 16 ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_12 :
    botB2bb1bbba_odBoxOk 16 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 16
      40 1 17 1 botB2bb1bbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od16_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od17_0 :
    botB2bb1bbba_odBoxOk 17 ⟨36, 37, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_1 :
    botB2bb1bbba_odBoxOk 17 ⟨74, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_2 :
    botB2bb1bbba_odBoxOk 17 ⟨75, 77, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_3 :
    botB2bb1bbba_odBoxOk 17 ⟨77, 79, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_4 :
    botB2bb1bbba_odBoxOk 17 ⟨79, 83, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_5 :
    botB2bb1bbba_odBoxOk 17 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_6 :
    botB2bb1bbba_odBoxOk 17 ⟨87, 91, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_7 :
    botB2bb1bbba_odBoxOk 17 ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_8 :
    botB2bb1bbba_odBoxOk 17 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_9 :
    botB2bb1bbba_odBoxOk 17 ⟨107, 115, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_10 :
    botB2bb1bbba_odBoxOk 17 ⟨115, 131, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_11 :
    botB2bb1bbba_odBoxOk 17 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_12 :
    botB2bb1bbba_odBoxOk 17 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 17
      40 1 18 1 botB2bb1bbba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od18_0 :
    botB2bb1bbba_odBoxOk 18 ⟨38, 39, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_1 :
    botB2bb1bbba_odBoxOk 18 ⟨39, 40, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_2 :
    botB2bb1bbba_odBoxOk 18 ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_3 :
    botB2bb1bbba_odBoxOk 18 ⟨41, 43, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_4 :
    botB2bb1bbba_odBoxOk 18 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_5 :
    botB2bb1bbba_odBoxOk 18 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_6 :
    botB2bb1bbba_odBoxOk 18 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_7 :
    botB2bb1bbba_odBoxOk 18 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_8 :
    botB2bb1bbba_odBoxOk 18 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_9 :
    botB2bb1bbba_odBoxOk 18 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_10 :
    botB2bb1bbba_odBoxOk 18 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_11 :
    botB2bb1bbba_odBoxOk 18 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_12 :
    botB2bb1bbba_odBoxOk 18 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 18
      40 1 19 1 botB2bb1bbba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od18_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od19_0 :
    botB2bb1bbba_odBoxOk 19 ⟨40, 41, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_1 :
    botB2bb1bbba_odBoxOk 19 ⟨82, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_2 :
    botB2bb1bbba_odBoxOk 19 ⟨83, 85, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_3 :
    botB2bb1bbba_odBoxOk 19 ⟨85, 87, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_4 :
    botB2bb1bbba_odBoxOk 19 ⟨87, 91, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_5 :
    botB2bb1bbba_odBoxOk 19 ⟨91, 95, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_6 :
    botB2bb1bbba_odBoxOk 19 ⟨95, 99, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_7 :
    botB2bb1bbba_odBoxOk 19 ⟨99, 107, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_8 :
    botB2bb1bbba_odBoxOk 19 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_9 :
    botB2bb1bbba_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_10 :
    botB2bb1bbba_odBoxOk 19 ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_11 :
    botB2bb1bbba_odBoxOk 19 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_12 :
    botB2bb1bbba_odBoxOk 19 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 19
      40 1 20 1 botB2bb1bbba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od20_0 :
    botB2bb1bbba_odBoxOk 20 ⟨42, 43, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_1 :
    botB2bb1bbba_odBoxOk 20 ⟨43, 44, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_2 :
    botB2bb1bbba_odBoxOk 20 ⟨44, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_3 :
    botB2bb1bbba_odBoxOk 20 ⟨45, 47, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_4 :
    botB2bb1bbba_odBoxOk 20 ⟨47, 49, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_5 :
    botB2bb1bbba_odBoxOk 20 ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_6 :
    botB2bb1bbba_odBoxOk 20 ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_7 :
    botB2bb1bbba_odBoxOk 20 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_8 :
    botB2bb1bbba_odBoxOk 20 ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_9 :
    botB2bb1bbba_odBoxOk 20 ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_10 :
    botB2bb1bbba_odBoxOk 20 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_11 :
    botB2bb1bbba_odBoxOk 20 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 20
      40 1 21 1 botB2bb1bbba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od20_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od21_0 :
    botB2bb1bbba_odBoxOk 21 ⟨44, 45, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_1 :
    botB2bb1bbba_odBoxOk 21 ⟨90, 91, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_2 :
    botB2bb1bbba_odBoxOk 21 ⟨91, 93, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_3 :
    botB2bb1bbba_odBoxOk 21 ⟨93, 95, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_4 :
    botB2bb1bbba_odBoxOk 21 ⟨95, 99, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_5 :
    botB2bb1bbba_odBoxOk 21 ⟨99, 103, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_6 :
    botB2bb1bbba_odBoxOk 21 ⟨103, 111, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_7 :
    botB2bb1bbba_odBoxOk 21 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_8 :
    botB2bb1bbba_odBoxOk 21 ⟨119, 127, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_9 :
    botB2bb1bbba_odBoxOk 21 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_10 :
    botB2bb1bbba_odBoxOk 21 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_11 :
    botB2bb1bbba_odBoxOk 21 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 21
      40 1 22 1 botB2bb1bbba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od21_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od22_0 :
    botB2bb1bbba_odBoxOk 22 ⟨46, 47, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_1 :
    botB2bb1bbba_odBoxOk 22 ⟨47, 48, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_2 :
    botB2bb1bbba_odBoxOk 22 ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_3 :
    botB2bb1bbba_odBoxOk 22 ⟨49, 51, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_4 :
    botB2bb1bbba_odBoxOk 22 ⟨51, 53, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_5 :
    botB2bb1bbba_odBoxOk 22 ⟨53, 57, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_6 :
    botB2bb1bbba_odBoxOk 22 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_7 :
    botB2bb1bbba_odBoxOk 22 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_8 :
    botB2bb1bbba_odBoxOk 22 ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_9 :
    botB2bb1bbba_odBoxOk 22 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_10 :
    botB2bb1bbba_odBoxOk 22 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 22
      40 1 23 1 botB2bb1bbba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od23_0 :
    botB2bb1bbba_odBoxOk 23 ⟨48, 49, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_1 :
    botB2bb1bbba_odBoxOk 23 ⟨98, 99, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_2 :
    botB2bb1bbba_odBoxOk 23 ⟨99, 101, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_3 :
    botB2bb1bbba_odBoxOk 23 ⟨101, 103, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_4 :
    botB2bb1bbba_odBoxOk 23 ⟨103, 107, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_5 :
    botB2bb1bbba_odBoxOk 23 ⟨107, 111, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_6 :
    botB2bb1bbba_odBoxOk 23 ⟨111, 119, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_7 :
    botB2bb1bbba_odBoxOk 23 ⟨119, 127, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_8 :
    botB2bb1bbba_odBoxOk 23 ⟨127, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_9 :
    botB2bb1bbba_odBoxOk 23 ⟨135, 151, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_10 :
    botB2bb1bbba_odBoxOk 23 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 23
      40 1 24 1 botB2bb1bbba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od23_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od24_0 :
    botB2bb1bbba_odBoxOk 24 ⟨50, 51, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_1 :
    botB2bb1bbba_odBoxOk 24 ⟨51, 52, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_2 :
    botB2bb1bbba_odBoxOk 24 ⟨26, 27, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_3 :
    botB2bb1bbba_odBoxOk 24 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_4 :
    botB2bb1bbba_odBoxOk 24 ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_5 :
    botB2bb1bbba_odBoxOk 24 ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_6 :
    botB2bb1bbba_odBoxOk 24 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_7 :
    botB2bb1bbba_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_8 :
    botB2bb1bbba_odBoxOk 24 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_9 :
    botB2bb1bbba_odBoxOk 24 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 24
      40 1 25 1 botB2bb1bbba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od25_0 :
    botB2bb1bbba_odBoxOk 25 ⟨52, 53, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_1 :
    botB2bb1bbba_odBoxOk 25 ⟨106, 107, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_2 :
    botB2bb1bbba_odBoxOk 25 ⟨107, 109, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_3 :
    botB2bb1bbba_odBoxOk 25 ⟨109, 111, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_4 :
    botB2bb1bbba_odBoxOk 25 ⟨111, 115, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_5 :
    botB2bb1bbba_odBoxOk 25 ⟨115, 119, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_6 :
    botB2bb1bbba_odBoxOk 25 ⟨119, 127, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_7 :
    botB2bb1bbba_odBoxOk 25 ⟨127, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_8 :
    botB2bb1bbba_odBoxOk 25 ⟨135, 143, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_9 :
    botB2bb1bbba_odBoxOk 25 ⟨143, 159, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_10 :
    botB2bb1bbba_odBoxOk 25 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 25
      40 1 26 1 botB2bb1bbba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od25_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od26_0 :
    botB2bb1bbba_odBoxOk 26 ⟨54, 55, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_1 :
    botB2bb1bbba_odBoxOk 26 ⟨55, 56, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_2 :
    botB2bb1bbba_odBoxOk 26 ⟨28, 29, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_3 :
    botB2bb1bbba_odBoxOk 26 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_4 :
    botB2bb1bbba_odBoxOk 26 ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_5 :
    botB2bb1bbba_odBoxOk 26 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_6 :
    botB2bb1bbba_odBoxOk 26 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_7 :
    botB2bb1bbba_odBoxOk 26 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_8 :
    botB2bb1bbba_odBoxOk 26 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 26
      40 1 27 1 botB2bb1bbba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od26_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od27_0 :
    botB2bb1bbba_odBoxOk 27 ⟨56, 57, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_1 :
    botB2bb1bbba_odBoxOk 27 ⟨114, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_2 :
    botB2bb1bbba_odBoxOk 27 ⟨115, 117, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_3 :
    botB2bb1bbba_odBoxOk 27 ⟨117, 121, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_4 :
    botB2bb1bbba_odBoxOk 27 ⟨121, 125, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_5 :
    botB2bb1bbba_odBoxOk 27 ⟨125, 129, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_6 :
    botB2bb1bbba_odBoxOk 27 ⟨129, 137, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_7 :
    botB2bb1bbba_odBoxOk 27 ⟨137, 145, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_8 :
    botB2bb1bbba_odBoxOk 27 ⟨145, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 27
      40 1 28 1 botB2bb1bbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od27_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od28_0 :
    botB2bb1bbba_odBoxOk 28 ⟨58, 59, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_1 :
    botB2bb1bbba_odBoxOk 28 ⟨59, 60, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_2 :
    botB2bb1bbba_odBoxOk 28 ⟨30, 31, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_3 :
    botB2bb1bbba_odBoxOk 28 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_4 :
    botB2bb1bbba_odBoxOk 28 ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_5 :
    botB2bb1bbba_odBoxOk 28 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_6 :
    botB2bb1bbba_odBoxOk 28 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_7 :
    botB2bb1bbba_odBoxOk 28 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 28
      40 1 29 1 botB2bb1bbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od28_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od29_0 :
    botB2bb1bbba_odBoxOk 29 ⟨60, 61, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_1 :
    botB2bb1bbba_odBoxOk 29 ⟨61, 62, 2, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_2 :
    botB2bb1bbba_odBoxOk 29 ⟨62, 63, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_3 :
    botB2bb1bbba_odBoxOk 29 ⟨63, 65, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_4 :
    botB2bb1bbba_odBoxOk 29 ⟨65, 67, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_5 :
    botB2bb1bbba_odBoxOk 29 ⟨67, 71, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_6 :
    botB2bb1bbba_odBoxOk 29 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_7 :
    botB2bb1bbba_odBoxOk 29 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 29
      40 1 30 1 botB2bb1bbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od29_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od30_0 :
    botB2bb1bbba_odBoxOk 30 ⟨62, 63, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_1 :
    botB2bb1bbba_odBoxOk 30 ⟨63, 64, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_2 :
    botB2bb1bbba_odBoxOk 30 ⟨32, 33, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_3 :
    botB2bb1bbba_odBoxOk 30 ⟨33, 34, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_4 :
    botB2bb1bbba_odBoxOk 30 ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_5 :
    botB2bb1bbba_odBoxOk 30 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_6 :
    botB2bb1bbba_odBoxOk 30 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 30
      40 1 31 1 botB2bb1bbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od30_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od31_0 :
    botB2bb1bbba_odBoxOk 31 ⟨64, 65, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_1 :
    botB2bb1bbba_odBoxOk 31 ⟨65, 66, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_2 :
    botB2bb1bbba_odBoxOk 31 ⟨66, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_3 :
    botB2bb1bbba_odBoxOk 31 ⟨67, 69, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_4 :
    botB2bb1bbba_odBoxOk 31 ⟨69, 71, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_5 :
    botB2bb1bbba_odBoxOk 31 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_6 :
    botB2bb1bbba_odBoxOk 31 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 31
      40 1 32 1 botB2bb1bbba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od31_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od32_0 :
    botB2bb1bbba_odBoxOk 32 ⟨66, 67, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_1 :
    botB2bb1bbba_odBoxOk 32 ⟨67, 68, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_2 :
    botB2bb1bbba_odBoxOk 32 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_3 :
    botB2bb1bbba_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_4 :
    botB2bb1bbba_odBoxOk 32 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_5 :
    botB2bb1bbba_odBoxOk 32 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 32
      40 1 33 1 botB2bb1bbba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od32_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od33_0 :
    botB2bb1bbba_odBoxOk 33 ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_1 :
    botB2bb1bbba_odBoxOk 33 ⟨69, 70, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_2 :
    botB2bb1bbba_odBoxOk 33 ⟨70, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_3 :
    botB2bb1bbba_odBoxOk 33 ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_4 :
    botB2bb1bbba_odBoxOk 33 ⟨73, 75, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_5 :
    botB2bb1bbba_odBoxOk 33 ⟨75, 79, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_6 :
    botB2bb1bbba_odBoxOk 33 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 33
      40 1 34 1 botB2bb1bbba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od33_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od34_0 :
    botB2bb1bbba_odBoxOk 34 ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od34_1 :
    botB2bb1bbba_odBoxOk 34 ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od34_2 :
    botB2bb1bbba_odBoxOk 34 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od34_3 :
    botB2bb1bbba_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od34_4 :
    botB2bb1bbba_odBoxOk 34 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 34
      40 1 35 1 botB2bb1bbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od34_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od35_0 :
    botB2bb1bbba_odBoxOk 35 ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od35_1 :
    botB2bb1bbba_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od35_2 :
    botB2bb1bbba_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od35_3 :
    botB2bb1bbba_odBoxOk 35 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od35_4 :
    botB2bb1bbba_odBoxOk 35 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 35
      40 1 36 1 botB2bb1bbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od36_0 :
    botB2bb1bbba_odBoxOk 36 ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od36_1 :
    botB2bb1bbba_odBoxOk 36 ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od36_2 :
    botB2bb1bbba_odBoxOk 36 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od36_3 :
    botB2bb1bbba_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 36
      40 1 37 1 botB2bb1bbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od37_0 :
    botB2bb1bbba_odBoxOk 37 ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od37_1 :
    botB2bb1bbba_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od37_2 :
    botB2bb1bbba_odBoxOk 37 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 37
      40 1 38 1 botB2bb1bbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od38_0 :
    botB2bb1bbba_odBoxOk 38 ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od38_1 :
    botB2bb1bbba_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 38
      40 1 39 1 botB2bb1bbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000
      40 1 botB2bb1bbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2bb1bbba_od0_ok
  | 1 => exact botB2bb1bbba_od1_ok
  | 2 => exact botB2bb1bbba_od2_ok
  | 3 => exact botB2bb1bbba_od3_ok
  | 4 => exact botB2bb1bbba_od4_ok
  | 5 => exact botB2bb1bbba_od5_ok
  | 6 => exact botB2bb1bbba_od6_ok
  | 7 => exact botB2bb1bbba_od7_ok
  | 8 => exact botB2bb1bbba_od8_ok
  | 9 => exact botB2bb1bbba_od9_ok
  | 10 => exact botB2bb1bbba_od10_ok
  | 11 => exact botB2bb1bbba_od11_ok
  | 12 => exact botB2bb1bbba_od12_ok
  | 13 => exact botB2bb1bbba_od13_ok
  | 14 => exact botB2bb1bbba_od14_ok
  | 15 => exact botB2bb1bbba_od15_ok
  | 16 => exact botB2bb1bbba_od16_ok
  | 17 => exact botB2bb1bbba_od17_ok
  | 18 => exact botB2bb1bbba_od18_ok
  | 19 => exact botB2bb1bbba_od19_ok
  | 20 => exact botB2bb1bbba_od20_ok
  | 21 => exact botB2bb1bbba_od21_ok
  | 22 => exact botB2bb1bbba_od22_ok
  | 23 => exact botB2bb1bbba_od23_ok
  | 24 => exact botB2bb1bbba_od24_ok
  | 25 => exact botB2bb1bbba_od25_ok
  | 26 => exact botB2bb1bbba_od26_ok
  | 27 => exact botB2bb1bbba_od27_ok
  | 28 => exact botB2bb1bbba_od28_ok
  | 29 => exact botB2bb1bbba_od29_ok
  | 30 => exact botB2bb1bbba_od30_ok
  | 31 => exact botB2bb1bbba_od31_ok
  | 32 => exact botB2bb1bbba_od32_ok
  | 33 => exact botB2bb1bbba_od33_ok
  | 34 => exact botB2bb1bbba_od34_ok
  | 35 => exact botB2bb1bbba_od35_ok
  | 36 => exact botB2bb1bbba_od36_ok
  | 37 => exact botB2bb1bbba_od37_ok
  | 38 => exact botB2bb1bbba_od38_ok
  | _ + 39 => simp [botB2bb1bbba_oddSpins] at hℓ

theorem botB2bb1bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82720 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82944 : ℝ) / 160000)
    (he0 : (191250 : ℝ) / 160000 ≤ de) (he1 : de ≤ (191625 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2bb1bbba_excluded_of_parts
    botB2bb1bbba_coneE_ok botB2bb1bbba_coneP_ok botB2bb1bbba_coneN_ok
    botB2bb1bbba_even_ok
    botB2bb1bbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
