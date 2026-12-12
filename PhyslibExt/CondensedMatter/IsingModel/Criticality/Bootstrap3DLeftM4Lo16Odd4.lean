/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo16Core

/-!
# Mixed Odd Chunk 4 for `[0.507,0.508]x[1.165,1.1725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..21]` for `m4lo_16` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_16_od9_0 :
    m4lo_16_odBoxOk 9
      ⟨40, 41, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_1 :
    m4lo_16_odBoxOk 9
      ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_2 :
    m4lo_16_odBoxOk 9
      ⟨42, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_3 :
    m4lo_16_odBoxOk 9
      ⟨43, 44, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_4 :
    m4lo_16_odBoxOk 9
      ⟨44, 45, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_5 :
    m4lo_16_odBoxOk 9
      ⟨45, 47, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_6 :
    m4lo_16_odBoxOk 9
      ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_7 :
    m4lo_16_odBoxOk 9
      ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_8 :
    m4lo_16_odBoxOk 9
      ⟨51, 55, 4, 28, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_9 :
    m4lo_16_odBoxOk 9
      ⟨55, 59, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_10 :
    m4lo_16_odBoxOk 9
      ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_11 :
    m4lo_16_odBoxOk 9
      ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_12 :
    m4lo_16_odBoxOk 9
      ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_13 :
    m4lo_16_odBoxOk 9
      ⟨71, 79, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_14 :
    m4lo_16_odBoxOk 9
      ⟨79, 87, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_15 :
    m4lo_16_odBoxOk 9
      ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_16 :
    m4lo_16_odBoxOk 9
      ⟨95, 103, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_17 :
    m4lo_16_odBoxOk 9
      ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_18 :
    m4lo_16_odBoxOk 9
      ⟨111, 127, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_19 :
    m4lo_16_odBoxOk 9
      ⟨127, 143, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_20 :
    m4lo_16_odBoxOk 9
      ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od9_21 :
    m4lo_16_odBoxOk 9
      ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 9
      40 1 10 1 m4lo_16_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od9_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od10_0 :
    m4lo_16_odBoxOk 10
      ⟨44, 45, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_1 :
    m4lo_16_odBoxOk 10
      ⟨45, 46, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_2 :
    m4lo_16_odBoxOk 10
      ⟨46, 47, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_3 :
    m4lo_16_odBoxOk 10
      ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_4 :
    m4lo_16_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_5 :
    m4lo_16_odBoxOk 10
      ⟨49, 50, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_6 :
    m4lo_16_odBoxOk 10
      ⟨25, 26, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_7 :
    m4lo_16_odBoxOk 10
      ⟨26, 27, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_8 :
    m4lo_16_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_9 :
    m4lo_16_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_10 :
    m4lo_16_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_11 :
    m4lo_16_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_12 :
    m4lo_16_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_13 :
    m4lo_16_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_14 :
    m4lo_16_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_15 :
    m4lo_16_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_16 :
    m4lo_16_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_17 :
    m4lo_16_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_18 :
    m4lo_16_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_19 :
    m4lo_16_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_20 :
    m4lo_16_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_21 :
    m4lo_16_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_22 :
    m4lo_16_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_23 :
    m4lo_16_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_24 :
    m4lo_16_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_25 :
    m4lo_16_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od10_26 :
    m4lo_16_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 10
      40 1 11 1 m4lo_16_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od11_0 :
    m4lo_16_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_1 :
    m4lo_16_odBoxOk 11
      ⟨49, 50, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_2 :
    m4lo_16_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_3 :
    m4lo_16_odBoxOk 11
      ⟨51, 52, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_4 :
    m4lo_16_odBoxOk 11
      ⟨26, 27, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_5 :
    m4lo_16_odBoxOk 11
      ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_6 :
    m4lo_16_odBoxOk 11
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_7 :
    m4lo_16_odBoxOk 11
      ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_8 :
    m4lo_16_odBoxOk 11
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_9 :
    m4lo_16_odBoxOk 11
      ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_10 :
    m4lo_16_odBoxOk 11
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_11 :
    m4lo_16_odBoxOk 11
      ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_12 :
    m4lo_16_odBoxOk 11
      ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_13 :
    m4lo_16_odBoxOk 11
      ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_14 :
    m4lo_16_odBoxOk 11
      ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_15 :
    m4lo_16_odBoxOk 11
      ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_16 :
    m4lo_16_odBoxOk 11
      ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_17 :
    m4lo_16_odBoxOk 11
      ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od11_18 :
    m4lo_16_odBoxOk 11
      ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 11
      40 1 12 1 m4lo_16_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od11_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od12_0 :
    m4lo_16_odBoxOk 12
      ⟨52, 53, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_1 :
    m4lo_16_odBoxOk 12
      ⟨53, 54, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_2 :
    m4lo_16_odBoxOk 12
      ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_3 :
    m4lo_16_odBoxOk 12
      ⟨55, 56, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_4 :
    m4lo_16_odBoxOk 12
      ⟨56, 57, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_5 :
    m4lo_16_odBoxOk 12
      ⟨57, 59, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_6 :
    m4lo_16_odBoxOk 12
      ⟨59, 61, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_7 :
    m4lo_16_odBoxOk 12
      ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_8 :
    m4lo_16_odBoxOk 12
      ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_9 :
    m4lo_16_odBoxOk 12
      ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_10 :
    m4lo_16_odBoxOk 12
      ⟨67, 71, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_11 :
    m4lo_16_odBoxOk 12
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_12 :
    m4lo_16_odBoxOk 12
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_13 :
    m4lo_16_odBoxOk 12
      ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_14 :
    m4lo_16_odBoxOk 12
      ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_15 :
    m4lo_16_odBoxOk 12
      ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_16 :
    m4lo_16_odBoxOk 12
      ⟨91, 99, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_17 :
    m4lo_16_odBoxOk 12
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_18 :
    m4lo_16_odBoxOk 12
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_19 :
    m4lo_16_odBoxOk 12
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_20 :
    m4lo_16_odBoxOk 12
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_21 :
    m4lo_16_odBoxOk 12
      ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_22 :
    m4lo_16_odBoxOk 12
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od12_23 :
    m4lo_16_odBoxOk 12
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 12
      40 1 13 1 m4lo_16_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od12_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od13_0 :
    m4lo_16_odBoxOk 13
      ⟨56, 57, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_1 :
    m4lo_16_odBoxOk 13
      ⟨57, 58, 4, 26, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_2 :
    m4lo_16_odBoxOk 13
      ⟨58, 59, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_3 :
    m4lo_16_odBoxOk 13
      ⟨59, 61, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_4 :
    m4lo_16_odBoxOk 13
      ⟨61, 63, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_5 :
    m4lo_16_odBoxOk 13
      ⟨63, 67, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_6 :
    m4lo_16_odBoxOk 13
      ⟨67, 71, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_7 :
    m4lo_16_odBoxOk 13
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_8 :
    m4lo_16_odBoxOk 13
      ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_9 :
    m4lo_16_odBoxOk 13
      ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_10 :
    m4lo_16_odBoxOk 13
      ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_11 :
    m4lo_16_odBoxOk 13
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_12 :
    m4lo_16_odBoxOk 13
      ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_13 :
    m4lo_16_odBoxOk 13
      ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_14 :
    m4lo_16_odBoxOk 13
      ⟨119, 135, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_15 :
    m4lo_16_odBoxOk 13
      ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od13_16 :
    m4lo_16_odBoxOk 13
      ⟨151, 160, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 13
      40 1 14 1 m4lo_16_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od14_0 :
    m4lo_16_odBoxOk 14
      ⟨30, 31, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_1 :
    m4lo_16_odBoxOk 14
      ⟨62, 63, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_2 :
    m4lo_16_odBoxOk 14
      ⟨63, 65, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_3 :
    m4lo_16_odBoxOk 14
      ⟨65, 67, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_4 :
    m4lo_16_odBoxOk 14
      ⟨67, 69, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_5 :
    m4lo_16_odBoxOk 14
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_6 :
    m4lo_16_odBoxOk 14
      ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_7 :
    m4lo_16_odBoxOk 14
      ⟨73, 77, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_8 :
    m4lo_16_odBoxOk 14
      ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_9 :
    m4lo_16_odBoxOk 14
      ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_10 :
    m4lo_16_odBoxOk 14
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_11 :
    m4lo_16_odBoxOk 14
      ⟨89, 93, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_12 :
    m4lo_16_odBoxOk 14
      ⟨93, 97, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_13 :
    m4lo_16_odBoxOk 14
      ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_14 :
    m4lo_16_odBoxOk 14
      ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_15 :
    m4lo_16_odBoxOk 14
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_16 :
    m4lo_16_odBoxOk 14
      ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_17 :
    m4lo_16_odBoxOk 14
      ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_18 :
    m4lo_16_odBoxOk 14
      ⟨137, 145, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_19 :
    m4lo_16_odBoxOk 14
      ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od14_20 :
    m4lo_16_odBoxOk 14
      ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 14
      40 1 15 1 m4lo_16_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od14_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od15_0 :
    m4lo_16_odBoxOk 15
      ⟨64, 65, 4, 24, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_1 :
    m4lo_16_odBoxOk 15
      ⟨65, 67, 4, 24, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_2 :
    m4lo_16_odBoxOk 15
      ⟨67, 69, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_3 :
    m4lo_16_odBoxOk 15
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_4 :
    m4lo_16_odBoxOk 15
      ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_5 :
    m4lo_16_odBoxOk 15
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_6 :
    m4lo_16_odBoxOk 15
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_7 :
    m4lo_16_odBoxOk 15
      ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_8 :
    m4lo_16_odBoxOk 15
      ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_9 :
    m4lo_16_odBoxOk 15
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_10 :
    m4lo_16_odBoxOk 15
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_11 :
    m4lo_16_odBoxOk 15
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_12 :
    m4lo_16_odBoxOk 15
      ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_13 :
    m4lo_16_odBoxOk 15
      ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od15_14 :
    m4lo_16_odBoxOk 15
      ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 15
      40 1 16 1 m4lo_16_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od16_0 :
    m4lo_16_odBoxOk 16
      ⟨34, 35, 2, 23, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_1 :
    m4lo_16_odBoxOk 16
      ⟨70, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_2 :
    m4lo_16_odBoxOk 16
      ⟨71, 73, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_3 :
    m4lo_16_odBoxOk 16
      ⟨73, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_4 :
    m4lo_16_odBoxOk 16
      ⟨75, 77, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_5 :
    m4lo_16_odBoxOk 16
      ⟨77, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_6 :
    m4lo_16_odBoxOk 16
      ⟨79, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_7 :
    m4lo_16_odBoxOk 16
      ⟨81, 85, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_8 :
    m4lo_16_odBoxOk 16
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_9 :
    m4lo_16_odBoxOk 16
      ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_10 :
    m4lo_16_odBoxOk 16
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_11 :
    m4lo_16_odBoxOk 16
      ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_12 :
    m4lo_16_odBoxOk 16
      ⟨101, 109, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_13 :
    m4lo_16_odBoxOk 16
      ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_14 :
    m4lo_16_odBoxOk 16
      ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_15 :
    m4lo_16_odBoxOk 16
      ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_16 :
    m4lo_16_odBoxOk 16
      ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_17 :
    m4lo_16_odBoxOk 16
      ⟨141, 149, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od16_18 :
    m4lo_16_odBoxOk 16
      ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 16
      40 1 17 1 m4lo_16_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od16_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od17_0 :
    m4lo_16_odBoxOk 17
      ⟨72, 73, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_1 :
    m4lo_16_odBoxOk 17
      ⟨73, 75, 4, 22, 6, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_2 :
    m4lo_16_odBoxOk 17
      ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_3 :
    m4lo_16_odBoxOk 17
      ⟨77, 81, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_4 :
    m4lo_16_odBoxOk 17
      ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_5 :
    m4lo_16_odBoxOk 17
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_6 :
    m4lo_16_odBoxOk 17
      ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_7 :
    m4lo_16_odBoxOk 17
      ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_8 :
    m4lo_16_odBoxOk 17
      ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_9 :
    m4lo_16_odBoxOk 17
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_10 :
    m4lo_16_odBoxOk 17
      ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_11 :
    m4lo_16_odBoxOk 17
      ⟨129, 145, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od17_12 :
    m4lo_16_odBoxOk 17
      ⟨145, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 17
      40 1 18 1 m4lo_16_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od17_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od18_0 :
    m4lo_16_odBoxOk 18
      ⟨38, 39, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_1 :
    m4lo_16_odBoxOk 18
      ⟨78, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_2 :
    m4lo_16_odBoxOk 18
      ⟨79, 81, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_3 :
    m4lo_16_odBoxOk 18
      ⟨81, 83, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_4 :
    m4lo_16_odBoxOk 18
      ⟨83, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_5 :
    m4lo_16_odBoxOk 18
      ⟨85, 87, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_6 :
    m4lo_16_odBoxOk 18
      ⟨87, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_7 :
    m4lo_16_odBoxOk 18
      ⟨89, 93, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_8 :
    m4lo_16_odBoxOk 18
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_9 :
    m4lo_16_odBoxOk 18
      ⟨97, 101, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_10 :
    m4lo_16_odBoxOk 18
      ⟨101, 105, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_11 :
    m4lo_16_odBoxOk 18
      ⟨105, 109, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_12 :
    m4lo_16_odBoxOk 18
      ⟨109, 117, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_13 :
    m4lo_16_odBoxOk 18
      ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_14 :
    m4lo_16_odBoxOk 18
      ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_15 :
    m4lo_16_odBoxOk 18
      ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_16 :
    m4lo_16_odBoxOk 18
      ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od18_17 :
    m4lo_16_odBoxOk 18
      ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 18
      40 1 19 1 m4lo_16_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od18_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od19_0 :
    m4lo_16_odBoxOk 19
      ⟨40, 41, 2, 20, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_1 :
    m4lo_16_odBoxOk 19
      ⟨41, 42, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_2 :
    m4lo_16_odBoxOk 19
      ⟨42, 43, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_3 :
    m4lo_16_odBoxOk 19
      ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_4 :
    m4lo_16_odBoxOk 19
      ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_5 :
    m4lo_16_odBoxOk 19
      ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_6 :
    m4lo_16_odBoxOk 19
      ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_7 :
    m4lo_16_odBoxOk 19
      ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_8 :
    m4lo_16_odBoxOk 19
      ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_9 :
    m4lo_16_odBoxOk 19
      ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_10 :
    m4lo_16_odBoxOk 19
      ⟨67, 75, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od19_11 :
    m4lo_16_odBoxOk 19
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 19
      40 1 20 1 m4lo_16_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od20_0 :
    m4lo_16_odBoxOk 20
      ⟨42, 43, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_1 :
    m4lo_16_odBoxOk 20
      ⟨43, 44, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_2 :
    m4lo_16_odBoxOk 20
      ⟨44, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_3 :
    m4lo_16_odBoxOk 20
      ⟨45, 46, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_4 :
    m4lo_16_odBoxOk 20
      ⟨46, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_5 :
    m4lo_16_odBoxOk 20
      ⟨47, 48, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_6 :
    m4lo_16_odBoxOk 20
      ⟨24, 25, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_7 :
    m4lo_16_odBoxOk 20
      ⟨25, 26, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_8 :
    m4lo_16_odBoxOk 20
      ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_9 :
    m4lo_16_odBoxOk 20
      ⟨27, 28, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_10 :
    m4lo_16_odBoxOk 20
      ⟨28, 29, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_11 :
    m4lo_16_odBoxOk 20
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_12 :
    m4lo_16_odBoxOk 20
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_13 :
    m4lo_16_odBoxOk 20
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_14 :
    m4lo_16_odBoxOk 20
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od20_15 :
    m4lo_16_odBoxOk 20
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 20
      40 1 21 1 m4lo_16_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od20_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_16_od21_0 :
    m4lo_16_odBoxOk 21
      ⟨44, 45, 2, 18, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_1 :
    m4lo_16_odBoxOk 21
      ⟨45, 46, 2, 18, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_2 :
    m4lo_16_odBoxOk 21
      ⟨23, 24, 1, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_3 :
    m4lo_16_odBoxOk 21
      ⟨24, 25, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_4 :
    m4lo_16_odBoxOk 21
      ⟨25, 27, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_5 :
    m4lo_16_odBoxOk 21
      ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_6 :
    m4lo_16_odBoxOk 21
      ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_7 :
    m4lo_16_odBoxOk 21
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_8 :
    m4lo_16_odBoxOk 21
      ⟨33, 37, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_16_od21_9 :
    m4lo_16_odBoxOk 21
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_16_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_16_pPos m4lo_16_pNeg m4lo_16_pPosCol m4lo_16_pNegCol
      1014 1016 2330 2345 2000 21
      40 1 22 1 m4lo_16_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_16_od21_9 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
