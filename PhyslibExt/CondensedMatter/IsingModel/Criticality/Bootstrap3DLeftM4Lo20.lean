/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo20Odd4

/-!
# Mixed Odd (Final) for `[0.507,0.508]x[1.195,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..38]` for `m4lo_20` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_20_od21_0 :
    m4lo_20_odBoxOk 21
      ⟨44, 45, 2, 18, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_1 :
    m4lo_20_odBoxOk 21
      ⟨45, 46, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_2 :
    m4lo_20_odBoxOk 21
      ⟨46, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_3 :
    m4lo_20_odBoxOk 21
      ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_4 :
    m4lo_20_odBoxOk 21
      ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_5 :
    m4lo_20_odBoxOk 21
      ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_6 :
    m4lo_20_odBoxOk 21
      ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_7 :
    m4lo_20_odBoxOk 21
      ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_8 :
    m4lo_20_odBoxOk 21
      ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_9 :
    m4lo_20_odBoxOk 21
      ⟨67, 75, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_10 :
    m4lo_20_odBoxOk 21
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 21
      40 1 22 1 m4lo_20_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od22_0 :
    m4lo_20_odBoxOk 22
      ⟨46, 47, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_1 :
    m4lo_20_odBoxOk 22
      ⟨47, 48, 2, 17, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_2 :
    m4lo_20_odBoxOk 22
      ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_3 :
    m4lo_20_odBoxOk 22
      ⟨49, 50, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_4 :
    m4lo_20_odBoxOk 22
      ⟨50, 51, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_5 :
    m4lo_20_odBoxOk 22
      ⟨51, 52, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_6 :
    m4lo_20_odBoxOk 22
      ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_7 :
    m4lo_20_odBoxOk 22
      ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_8 :
    m4lo_20_odBoxOk 22
      ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_9 :
    m4lo_20_odBoxOk 22
      ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_10 :
    m4lo_20_odBoxOk 22
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_11 :
    m4lo_20_odBoxOk 22
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_12 :
    m4lo_20_odBoxOk 22
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_13 :
    m4lo_20_odBoxOk 22
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_14 :
    m4lo_20_odBoxOk 22
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 22
      40 1 23 1 m4lo_20_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od22_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od23_0 :
    m4lo_20_odBoxOk 23
      ⟨48, 49, 2, 16, 6, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_1 :
    m4lo_20_odBoxOk 23
      ⟨49, 50, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_2 :
    m4lo_20_odBoxOk 23
      ⟨25, 26, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_3 :
    m4lo_20_odBoxOk 23
      ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_4 :
    m4lo_20_odBoxOk 23
      ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_5 :
    m4lo_20_odBoxOk 23
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_6 :
    m4lo_20_odBoxOk 23
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_7 :
    m4lo_20_odBoxOk 23
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_8 :
    m4lo_20_odBoxOk 23
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_9 :
    m4lo_20_odBoxOk 23
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 23
      40 1 24 1 m4lo_20_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od24_0 :
    m4lo_20_odBoxOk 24
      ⟨50, 51, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_1 :
    m4lo_20_odBoxOk 24
      ⟨51, 52, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_2 :
    m4lo_20_odBoxOk 24
      ⟨52, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_3 :
    m4lo_20_odBoxOk 24
      ⟨53, 54, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_4 :
    m4lo_20_odBoxOk 24
      ⟨27, 28, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_5 :
    m4lo_20_odBoxOk 24
      ⟨28, 29, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_6 :
    m4lo_20_odBoxOk 24
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_7 :
    m4lo_20_odBoxOk 24
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_8 :
    m4lo_20_odBoxOk 24
      ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_9 :
    m4lo_20_odBoxOk 24
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_10 :
    m4lo_20_odBoxOk 24
      ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_11 :
    m4lo_20_odBoxOk 24
      ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_12 :
    m4lo_20_odBoxOk 24
      ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_13 :
    m4lo_20_odBoxOk 24
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 24
      40 1 25 1 m4lo_20_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od24_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od25_0 :
    m4lo_20_odBoxOk 25
      ⟨52, 53, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_1 :
    m4lo_20_odBoxOk 25
      ⟨53, 54, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_2 :
    m4lo_20_odBoxOk 25
      ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_3 :
    m4lo_20_odBoxOk 25
      ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_4 :
    m4lo_20_odBoxOk 25
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_5 :
    m4lo_20_odBoxOk 25
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_6 :
    m4lo_20_odBoxOk 25
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_7 :
    m4lo_20_odBoxOk 25
      ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_8 :
    m4lo_20_odBoxOk 25
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 25
      40 1 26 1 m4lo_20_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od26_0 :
    m4lo_20_odBoxOk 26
      ⟨54, 55, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_1 :
    m4lo_20_odBoxOk 26
      ⟨55, 56, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_2 :
    m4lo_20_odBoxOk 26
      ⟨56, 57, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_3 :
    m4lo_20_odBoxOk 26
      ⟨57, 59, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_4 :
    m4lo_20_odBoxOk 26
      ⟨59, 61, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_5 :
    m4lo_20_odBoxOk 26
      ⟨61, 63, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_6 :
    m4lo_20_odBoxOk 26
      ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_7 :
    m4lo_20_odBoxOk 26
      ⟨65, 67, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_8 :
    m4lo_20_odBoxOk 26
      ⟨67, 69, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_9 :
    m4lo_20_odBoxOk 26
      ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_10 :
    m4lo_20_odBoxOk 26
      ⟨146, 153, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_11 :
    m4lo_20_odBoxOk 26
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 26
      40 1 27 1 m4lo_20_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od27_0 :
    m4lo_20_odBoxOk 27
      ⟨56, 57, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_1 :
    m4lo_20_odBoxOk 27
      ⟨57, 58, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_2 :
    m4lo_20_odBoxOk 27
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_3 :
    m4lo_20_odBoxOk 27
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_4 :
    m4lo_20_odBoxOk 27
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_5 :
    m4lo_20_odBoxOk 27
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_6 :
    m4lo_20_odBoxOk 27
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_7 :
    m4lo_20_odBoxOk 27
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 27
      40 1 28 1 m4lo_20_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od28_0 :
    m4lo_20_odBoxOk 28
      ⟨58, 59, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_1 :
    m4lo_20_odBoxOk 28
      ⟨59, 60, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_2 :
    m4lo_20_odBoxOk 28
      ⟨60, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_3 :
    m4lo_20_odBoxOk 28
      ⟨61, 63, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_4 :
    m4lo_20_odBoxOk 28
      ⟨63, 65, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_5 :
    m4lo_20_odBoxOk 28
      ⟨65, 67, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_6 :
    m4lo_20_odBoxOk 28
      ⟨67, 69, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_7 :
    m4lo_20_odBoxOk 28
      ⟨69, 71, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_8 :
    m4lo_20_odBoxOk 28
      ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_9 :
    m4lo_20_odBoxOk 28
      ⟨73, 77, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_10 :
    m4lo_20_odBoxOk 28
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od28_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 28
      40 1 29 1 m4lo_20_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od28_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od29_0 :
    m4lo_20_odBoxOk 29
      ⟨60, 61, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_1 :
    m4lo_20_odBoxOk 29
      ⟨61, 62, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_2 :
    m4lo_20_odBoxOk 29
      ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_3 :
    m4lo_20_odBoxOk 29
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_4 :
    m4lo_20_odBoxOk 29
      ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_5 :
    m4lo_20_odBoxOk 29
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_6 :
    m4lo_20_odBoxOk 29
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od29_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 29
      40 1 30 1 m4lo_20_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od30_0 :
    m4lo_20_odBoxOk 30
      ⟨62, 63, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_1 :
    m4lo_20_odBoxOk 30
      ⟨63, 64, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_2 :
    m4lo_20_odBoxOk 30
      ⟨32, 33, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_3 :
    m4lo_20_odBoxOk 30
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_4 :
    m4lo_20_odBoxOk 30
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_5 :
    m4lo_20_odBoxOk 30
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_6 :
    m4lo_20_odBoxOk 30
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_7 :
    m4lo_20_odBoxOk 30
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_8 :
    m4lo_20_odBoxOk 30
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_9 :
    m4lo_20_odBoxOk 30
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 30
      40 1 31 1 m4lo_20_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od31_0 :
    m4lo_20_odBoxOk 31
      ⟨64, 65, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_1 :
    m4lo_20_odBoxOk 31
      ⟨65, 66, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_2 :
    m4lo_20_odBoxOk 31
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_3 :
    m4lo_20_odBoxOk 31
      ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_4 :
    m4lo_20_odBoxOk 31
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_5 :
    m4lo_20_odBoxOk 31
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od31_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 31
      40 1 32 1 m4lo_20_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od32_0 :
    m4lo_20_odBoxOk 32
      ⟨66, 67, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_1 :
    m4lo_20_odBoxOk 32
      ⟨67, 68, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_2 :
    m4lo_20_odBoxOk 32
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_3 :
    m4lo_20_odBoxOk 32
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_4 :
    m4lo_20_odBoxOk 32
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_5 :
    m4lo_20_odBoxOk 32
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_6 :
    m4lo_20_odBoxOk 32
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_7 :
    m4lo_20_odBoxOk 32
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od32_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 32
      40 1 33 1 m4lo_20_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od33_0 :
    m4lo_20_odBoxOk 33
      ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od33_1 :
    m4lo_20_odBoxOk 33
      ⟨69, 70, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od33_2 :
    m4lo_20_odBoxOk 33
      ⟨35, 36, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od33_3 :
    m4lo_20_odBoxOk 33
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od33_4 :
    m4lo_20_odBoxOk 33
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od33_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 33
      40 1 34 1 m4lo_20_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od33_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od34_0 :
    m4lo_20_odBoxOk 34
      ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_1 :
    m4lo_20_odBoxOk 34
      ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_2 :
    m4lo_20_odBoxOk 34
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_3 :
    m4lo_20_odBoxOk 34
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_4 :
    m4lo_20_odBoxOk 34
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_5 :
    m4lo_20_odBoxOk 34
      ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 34
      40 1 35 1 m4lo_20_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od35_0 :
    m4lo_20_odBoxOk 35
      ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od35_1 :
    m4lo_20_odBoxOk 35
      ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od35_2 :
    m4lo_20_odBoxOk 35
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od35_3 :
    m4lo_20_odBoxOk 35
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 35
      40 1 36 1 m4lo_20_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od36_0 :
    m4lo_20_odBoxOk 36
      ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od36_1 :
    m4lo_20_odBoxOk 36
      ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od36_2 :
    m4lo_20_odBoxOk 36
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od36_3 :
    m4lo_20_odBoxOk 36
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 36
      40 1 37 1 m4lo_20_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od37_0 :
    m4lo_20_odBoxOk 37
      ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od37_1 :
    m4lo_20_odBoxOk 37
      ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od37_2 :
    m4lo_20_odBoxOk 37
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 37
      40 1 38 1 m4lo_20_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_od38_0 :
    m4lo_20_odBoxOk 38
      ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_20_od38_1 :
    m4lo_20_odBoxOk 38
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_20_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000 38
      40 1 39 1 m4lo_20_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_20_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_20_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      m4lo_20_pPos m4lo_20_pNeg m4lo_20_pPosCol m4lo_20_pNegCol
      1014 1016 2390 2405 2000
      40 1 m4lo_20_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m4lo_20_od0_ok
  | 1 => exact m4lo_20_od1_ok
  | 2 => exact m4lo_20_od2_ok
  | 3 => exact m4lo_20_od3_ok
  | 4 => exact m4lo_20_od4_ok
  | 5 => exact m4lo_20_od5_ok
  | 6 => exact m4lo_20_od6_ok
  | 7 => exact m4lo_20_od7_ok
  | 8 => exact m4lo_20_od8_ok
  | 9 => exact m4lo_20_od9_ok
  | 10 => exact m4lo_20_od10_ok
  | 11 => exact m4lo_20_od11_ok
  | 12 => exact m4lo_20_od12_ok
  | 13 => exact m4lo_20_od13_ok
  | 14 => exact m4lo_20_od14_ok
  | 15 => exact m4lo_20_od15_ok
  | 16 => exact m4lo_20_od16_ok
  | 17 => exact m4lo_20_od17_ok
  | 18 => exact m4lo_20_od18_ok
  | 19 => exact m4lo_20_od19_ok
  | 20 => exact m4lo_20_od20_ok
  | 21 => exact m4lo_20_od21_ok
  | 22 => exact m4lo_20_od22_ok
  | 23 => exact m4lo_20_od23_ok
  | 24 => exact m4lo_20_od24_ok
  | 25 => exact m4lo_20_od25_ok
  | 26 => exact m4lo_20_od26_ok
  | 27 => exact m4lo_20_od27_ok
  | 28 => exact m4lo_20_od28_ok
  | 29 => exact m4lo_20_od29_ok
  | 30 => exact m4lo_20_od30_ok
  | 31 => exact m4lo_20_od31_ok
  | 32 => exact m4lo_20_od32_ok
  | 33 => exact m4lo_20_od33_ok
  | 34 => exact m4lo_20_od34_ok
  | 35 => exact m4lo_20_od35_ok
  | 36 => exact m4lo_20_od36_ok
  | 37 => exact m4lo_20_od37_ok
  | 38 => exact m4lo_20_od38_ok
  | _ + 39 => simp [m4lo_20_oddSpins] at hℓ

theorem m4lo_20_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1014 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1016 : ℝ) / 2000)
    (he0 : (2390 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2405 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  m4lo_20_excluded_of_parts
    m4lo_20_coneE_ok m4lo_20_coneP_ok m4lo_20_coneN_ok
    m4lo_20_even_ok
    m4lo_20_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
