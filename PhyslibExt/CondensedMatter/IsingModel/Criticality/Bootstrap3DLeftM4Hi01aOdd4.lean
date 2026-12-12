/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01aCore

/-!
# Mixed Odd Chunk 4 for `[0.506,0.5065]x[1.2625,1.26625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..30]` for `m4hi_01a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_01a_od10_0 :
    m4hi_01a_odBoxOk 10
      ⟨44, 45, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_1 :
    m4hi_01a_odBoxOk 10
      ⟨45, 46, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_2 :
    m4hi_01a_odBoxOk 10
      ⟨46, 47, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_3 :
    m4hi_01a_odBoxOk 10
      ⟨47, 48, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_4 :
    m4hi_01a_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_5 :
    m4hi_01a_odBoxOk 10
      ⟨49, 50, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_6 :
    m4hi_01a_odBoxOk 10
      ⟨25, 26, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_7 :
    m4hi_01a_odBoxOk 10
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_8 :
    m4hi_01a_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_9 :
    m4hi_01a_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_10 :
    m4hi_01a_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_11 :
    m4hi_01a_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_12 :
    m4hi_01a_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_13 :
    m4hi_01a_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_14 :
    m4hi_01a_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_15 :
    m4hi_01a_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_16 :
    m4hi_01a_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_17 :
    m4hi_01a_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_18 :
    m4hi_01a_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_19 :
    m4hi_01a_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_20 :
    m4hi_01a_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_21 :
    m4hi_01a_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_22 :
    m4hi_01a_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_23 :
    m4hi_01a_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_24 :
    m4hi_01a_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_25 :
    m4hi_01a_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od10_26 :
    m4hi_01a_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 10
      40 1 11 1 m4hi_01a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od11_0 :
    m4hi_01a_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_1 :
    m4hi_01a_odBoxOk 11
      ⟨49, 50, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_2 :
    m4hi_01a_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_3 :
    m4hi_01a_odBoxOk 11
      ⟨51, 52, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_4 :
    m4hi_01a_odBoxOk 11
      ⟨26, 27, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_5 :
    m4hi_01a_odBoxOk 11
      ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_6 :
    m4hi_01a_odBoxOk 11
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_7 :
    m4hi_01a_odBoxOk 11
      ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_8 :
    m4hi_01a_odBoxOk 11
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_9 :
    m4hi_01a_odBoxOk 11
      ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_10 :
    m4hi_01a_odBoxOk 11
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_11 :
    m4hi_01a_odBoxOk 11
      ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_12 :
    m4hi_01a_odBoxOk 11
      ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_13 :
    m4hi_01a_odBoxOk 11
      ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_14 :
    m4hi_01a_odBoxOk 11
      ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_15 :
    m4hi_01a_odBoxOk 11
      ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_16 :
    m4hi_01a_odBoxOk 11
      ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_17 :
    m4hi_01a_odBoxOk 11
      ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od11_18 :
    m4hi_01a_odBoxOk 11
      ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 11
      40 1 12 1 m4hi_01a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od11_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od12_0 :
    m4hi_01a_odBoxOk 12
      ⟨52, 53, 4, 27, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_1 :
    m4hi_01a_odBoxOk 12
      ⟨53, 54, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_2 :
    m4hi_01a_odBoxOk 12
      ⟨54, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_3 :
    m4hi_01a_odBoxOk 12
      ⟨55, 56, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_4 :
    m4hi_01a_odBoxOk 12
      ⟨56, 57, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_5 :
    m4hi_01a_odBoxOk 12
      ⟨57, 59, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_6 :
    m4hi_01a_odBoxOk 12
      ⟨59, 61, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_7 :
    m4hi_01a_odBoxOk 12
      ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_8 :
    m4hi_01a_odBoxOk 12
      ⟨63, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_9 :
    m4hi_01a_odBoxOk 12
      ⟨65, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_10 :
    m4hi_01a_odBoxOk 12
      ⟨67, 71, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_11 :
    m4hi_01a_odBoxOk 12
      ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_12 :
    m4hi_01a_odBoxOk 12
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_13 :
    m4hi_01a_odBoxOk 12
      ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_14 :
    m4hi_01a_odBoxOk 12
      ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_15 :
    m4hi_01a_odBoxOk 12
      ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_16 :
    m4hi_01a_odBoxOk 12
      ⟨91, 99, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_17 :
    m4hi_01a_odBoxOk 12
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_18 :
    m4hi_01a_odBoxOk 12
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_19 :
    m4hi_01a_odBoxOk 12
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_20 :
    m4hi_01a_odBoxOk 12
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_21 :
    m4hi_01a_odBoxOk 12
      ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_22 :
    m4hi_01a_odBoxOk 12
      ⟨139, 147, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od12_23 :
    m4hi_01a_odBoxOk 12
      ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 12
      40 1 13 1 m4hi_01a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od12_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od13_0 :
    m4hi_01a_odBoxOk 13
      ⟨56, 57, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_1 :
    m4hi_01a_odBoxOk 13
      ⟨57, 58, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_2 :
    m4hi_01a_odBoxOk 13
      ⟨58, 59, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_3 :
    m4hi_01a_odBoxOk 13
      ⟨59, 60, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_4 :
    m4hi_01a_odBoxOk 13
      ⟨30, 31, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_5 :
    m4hi_01a_odBoxOk 13
      ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_6 :
    m4hi_01a_odBoxOk 13
      ⟨16, 17, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_7 :
    m4hi_01a_odBoxOk 13
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_8 :
    m4hi_01a_odBoxOk 13
      ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_9 :
    m4hi_01a_odBoxOk 13
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_10 :
    m4hi_01a_odBoxOk 13
      ⟨20, 22, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_11 :
    m4hi_01a_odBoxOk 13
      ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_12 :
    m4hi_01a_odBoxOk 13
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_13 :
    m4hi_01a_odBoxOk 13
      ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_14 :
    m4hi_01a_odBoxOk 13
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_15 :
    m4hi_01a_odBoxOk 13
      ⟨30, 34, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_16 :
    m4hi_01a_odBoxOk 13
      ⟨34, 38, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od13_17 :
    m4hi_01a_odBoxOk 13
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od13_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 13
      40 1 14 1 m4hi_01a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od13_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od14_0 :
    m4hi_01a_odBoxOk 14
      ⟨30, 31, 2, 25, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_1 :
    m4hi_01a_odBoxOk 14
      ⟨62, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_2 :
    m4hi_01a_odBoxOk 14
      ⟨63, 64, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_3 :
    m4hi_01a_odBoxOk 14
      ⟨32, 33, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_4 :
    m4hi_01a_odBoxOk 14
      ⟨33, 34, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_5 :
    m4hi_01a_odBoxOk 14
      ⟨34, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_6 :
    m4hi_01a_odBoxOk 14
      ⟨35, 36, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_7 :
    m4hi_01a_odBoxOk 14
      ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_8 :
    m4hi_01a_odBoxOk 14
      ⟨37, 39, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_9 :
    m4hi_01a_odBoxOk 14
      ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_10 :
    m4hi_01a_odBoxOk 14
      ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_11 :
    m4hi_01a_odBoxOk 14
      ⟨43, 45, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_12 :
    m4hi_01a_odBoxOk 14
      ⟨45, 47, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_13 :
    m4hi_01a_odBoxOk 14
      ⟨47, 49, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_14 :
    m4hi_01a_odBoxOk 14
      ⟨49, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_15 :
    m4hi_01a_odBoxOk 14
      ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_16 :
    m4hi_01a_odBoxOk 14
      ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_17 :
    m4hi_01a_odBoxOk 14
      ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_18 :
    m4hi_01a_odBoxOk 14
      ⟨65, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_19 :
    m4hi_01a_odBoxOk 14
      ⟨69, 73, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od14_20 :
    m4hi_01a_odBoxOk 14
      ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od14_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 14
      40 1 15 1 m4hi_01a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od14_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od15_0 :
    m4hi_01a_odBoxOk 15
      ⟨64, 65, 4, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_1 :
    m4hi_01a_odBoxOk 15
      ⟨65, 67, 4, 24, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_2 :
    m4hi_01a_odBoxOk 15
      ⟨67, 69, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_3 :
    m4hi_01a_odBoxOk 15
      ⟨69, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_4 :
    m4hi_01a_odBoxOk 15
      ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_5 :
    m4hi_01a_odBoxOk 15
      ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_6 :
    m4hi_01a_odBoxOk 15
      ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_7 :
    m4hi_01a_odBoxOk 15
      ⟨83, 91, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_8 :
    m4hi_01a_odBoxOk 15
      ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_9 :
    m4hi_01a_odBoxOk 15
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_10 :
    m4hi_01a_odBoxOk 15
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_11 :
    m4hi_01a_odBoxOk 15
      ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_12 :
    m4hi_01a_odBoxOk 15
      ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_13 :
    m4hi_01a_odBoxOk 15
      ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od15_14 :
    m4hi_01a_odBoxOk 15
      ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od15_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 15
      40 1 16 1 m4hi_01a_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od16_0 :
    m4hi_01a_odBoxOk 16
      ⟨34, 35, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_1 :
    m4hi_01a_odBoxOk 16
      ⟨70, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_2 :
    m4hi_01a_odBoxOk 16
      ⟨71, 73, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_3 :
    m4hi_01a_odBoxOk 16
      ⟨73, 75, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_4 :
    m4hi_01a_odBoxOk 16
      ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_5 :
    m4hi_01a_odBoxOk 16
      ⟨77, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_6 :
    m4hi_01a_odBoxOk 16
      ⟨79, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_7 :
    m4hi_01a_odBoxOk 16
      ⟨81, 85, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_8 :
    m4hi_01a_odBoxOk 16
      ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_9 :
    m4hi_01a_odBoxOk 16
      ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_10 :
    m4hi_01a_odBoxOk 16
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_11 :
    m4hi_01a_odBoxOk 16
      ⟨97, 101, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_12 :
    m4hi_01a_odBoxOk 16
      ⟨101, 105, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_13 :
    m4hi_01a_odBoxOk 16
      ⟨105, 113, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_14 :
    m4hi_01a_odBoxOk 16
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_15 :
    m4hi_01a_odBoxOk 16
      ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_16 :
    m4hi_01a_odBoxOk 16
      ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_17 :
    m4hi_01a_odBoxOk 16
      ⟨137, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_18 :
    m4hi_01a_odBoxOk 16
      ⟨290, 305, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od16_19 :
    m4hi_01a_odBoxOk 16
      ⟨305, 320, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od16_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 16
      40 1 17 1 m4hi_01a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od16_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od17_0 :
    m4hi_01a_odBoxOk 17
      ⟨72, 73, 4, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_1 :
    m4hi_01a_odBoxOk 17
      ⟨73, 75, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_2 :
    m4hi_01a_odBoxOk 17
      ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_3 :
    m4hi_01a_odBoxOk 17
      ⟨77, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_4 :
    m4hi_01a_odBoxOk 17
      ⟨79, 83, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_5 :
    m4hi_01a_odBoxOk 17
      ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_6 :
    m4hi_01a_odBoxOk 17
      ⟨87, 91, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_7 :
    m4hi_01a_odBoxOk 17
      ⟨91, 99, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_8 :
    m4hi_01a_odBoxOk 17
      ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_9 :
    m4hi_01a_odBoxOk 17
      ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_10 :
    m4hi_01a_odBoxOk 17
      ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_11 :
    m4hi_01a_odBoxOk 17
      ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_12 :
    m4hi_01a_odBoxOk 17
      ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od17_13 :
    m4hi_01a_odBoxOk 17
      ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od17_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 17
      40 1 18 1 m4hi_01a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od18_0 :
    m4hi_01a_odBoxOk 18
      ⟨38, 39, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_1 :
    m4hi_01a_odBoxOk 18
      ⟨78, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_2 :
    m4hi_01a_odBoxOk 18
      ⟨79, 81, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_3 :
    m4hi_01a_odBoxOk 18
      ⟨81, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_4 :
    m4hi_01a_odBoxOk 18
      ⟨83, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_5 :
    m4hi_01a_odBoxOk 18
      ⟨85, 87, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_6 :
    m4hi_01a_odBoxOk 18
      ⟨87, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_7 :
    m4hi_01a_odBoxOk 18
      ⟨89, 93, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_8 :
    m4hi_01a_odBoxOk 18
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_9 :
    m4hi_01a_odBoxOk 18
      ⟨97, 101, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_10 :
    m4hi_01a_odBoxOk 18
      ⟨101, 105, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_11 :
    m4hi_01a_odBoxOk 18
      ⟨105, 109, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_12 :
    m4hi_01a_odBoxOk 18
      ⟨109, 117, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_13 :
    m4hi_01a_odBoxOk 18
      ⟨117, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_14 :
    m4hi_01a_odBoxOk 18
      ⟨125, 133, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_15 :
    m4hi_01a_odBoxOk 18
      ⟨133, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_16 :
    m4hi_01a_odBoxOk 18
      ⟨141, 149, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od18_17 :
    m4hi_01a_odBoxOk 18
      ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od18_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 18
      40 1 19 1 m4hi_01a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od18_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od19_0 :
    m4hi_01a_odBoxOk 19
      ⟨40, 41, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_1 :
    m4hi_01a_odBoxOk 19
      ⟨82, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_2 :
    m4hi_01a_odBoxOk 19
      ⟨83, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_3 :
    m4hi_01a_odBoxOk 19
      ⟨85, 89, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_4 :
    m4hi_01a_odBoxOk 19
      ⟨89, 93, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_5 :
    m4hi_01a_odBoxOk 19
      ⟨93, 97, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_6 :
    m4hi_01a_odBoxOk 19
      ⟨97, 105, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_7 :
    m4hi_01a_odBoxOk 19
      ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_8 :
    m4hi_01a_odBoxOk 19
      ⟨113, 121, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_9 :
    m4hi_01a_odBoxOk 19
      ⟨121, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_10 :
    m4hi_01a_odBoxOk 19
      ⟨129, 145, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od19_11 :
    m4hi_01a_odBoxOk 19
      ⟨145, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od19_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 19
      40 1 20 1 m4hi_01a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od20_0 :
    m4hi_01a_odBoxOk 20
      ⟨42, 43, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_1 :
    m4hi_01a_odBoxOk 20
      ⟨43, 44, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_2 :
    m4hi_01a_odBoxOk 20
      ⟨44, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_3 :
    m4hi_01a_odBoxOk 20
      ⟨45, 46, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_4 :
    m4hi_01a_odBoxOk 20
      ⟨46, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_5 :
    m4hi_01a_odBoxOk 20
      ⟨47, 48, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_6 :
    m4hi_01a_odBoxOk 20
      ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_7 :
    m4hi_01a_odBoxOk 20
      ⟨49, 51, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_8 :
    m4hi_01a_odBoxOk 20
      ⟨51, 53, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_9 :
    m4hi_01a_odBoxOk 20
      ⟨53, 55, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_10 :
    m4hi_01a_odBoxOk 20
      ⟨55, 57, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_11 :
    m4hi_01a_odBoxOk 20
      ⟨57, 59, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_12 :
    m4hi_01a_odBoxOk 20
      ⟨59, 63, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_13 :
    m4hi_01a_odBoxOk 20
      ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_14 :
    m4hi_01a_odBoxOk 20
      ⟨67, 71, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_15 :
    m4hi_01a_odBoxOk 20
      ⟨71, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od20_16 :
    m4hi_01a_odBoxOk 20
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od20_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 20
      40 1 21 1 m4hi_01a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od20_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od21_0 :
    m4hi_01a_odBoxOk 21
      ⟨44, 45, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_1 :
    m4hi_01a_odBoxOk 21
      ⟨45, 46, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_2 :
    m4hi_01a_odBoxOk 21
      ⟨46, 47, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_3 :
    m4hi_01a_odBoxOk 21
      ⟨47, 49, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_4 :
    m4hi_01a_odBoxOk 21
      ⟨49, 51, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_5 :
    m4hi_01a_odBoxOk 21
      ⟨51, 55, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_6 :
    m4hi_01a_odBoxOk 21
      ⟨55, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_7 :
    m4hi_01a_odBoxOk 21
      ⟨59, 63, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_8 :
    m4hi_01a_odBoxOk 21
      ⟨63, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_9 :
    m4hi_01a_odBoxOk 21
      ⟨67, 75, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od21_10 :
    m4hi_01a_odBoxOk 21
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od21_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 21
      40 1 22 1 m4hi_01a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od22_0 :
    m4hi_01a_odBoxOk 22
      ⟨46, 47, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_1 :
    m4hi_01a_odBoxOk 22
      ⟨47, 48, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_2 :
    m4hi_01a_odBoxOk 22
      ⟨48, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_3 :
    m4hi_01a_odBoxOk 22
      ⟨49, 50, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_4 :
    m4hi_01a_odBoxOk 22
      ⟨50, 51, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_5 :
    m4hi_01a_odBoxOk 22
      ⟨51, 52, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_6 :
    m4hi_01a_odBoxOk 22
      ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_7 :
    m4hi_01a_odBoxOk 22
      ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_8 :
    m4hi_01a_odBoxOk 22
      ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_9 :
    m4hi_01a_odBoxOk 22
      ⟨29, 30, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_10 :
    m4hi_01a_odBoxOk 22
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_11 :
    m4hi_01a_odBoxOk 22
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_12 :
    m4hi_01a_odBoxOk 22
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_13 :
    m4hi_01a_odBoxOk 22
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od22_14 :
    m4hi_01a_odBoxOk 22
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od22_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 22
      40 1 23 1 m4hi_01a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od22_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od23_0 :
    m4hi_01a_odBoxOk 23
      ⟨48, 49, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_1 :
    m4hi_01a_odBoxOk 23
      ⟨49, 50, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_2 :
    m4hi_01a_odBoxOk 23
      ⟨25, 26, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_3 :
    m4hi_01a_odBoxOk 23
      ⟨26, 27, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_4 :
    m4hi_01a_odBoxOk 23
      ⟨27, 29, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_5 :
    m4hi_01a_odBoxOk 23
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_6 :
    m4hi_01a_odBoxOk 23
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_7 :
    m4hi_01a_odBoxOk 23
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_8 :
    m4hi_01a_odBoxOk 23
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od23_9 :
    m4hi_01a_odBoxOk 23
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od23_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 23
      40 1 24 1 m4hi_01a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od24_0 :
    m4hi_01a_odBoxOk 24
      ⟨50, 51, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_1 :
    m4hi_01a_odBoxOk 24
      ⟨51, 52, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_2 :
    m4hi_01a_odBoxOk 24
      ⟨52, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_3 :
    m4hi_01a_odBoxOk 24
      ⟨53, 54, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_4 :
    m4hi_01a_odBoxOk 24
      ⟨27, 28, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_5 :
    m4hi_01a_odBoxOk 24
      ⟨28, 29, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_6 :
    m4hi_01a_odBoxOk 24
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_7 :
    m4hi_01a_odBoxOk 24
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_8 :
    m4hi_01a_odBoxOk 24
      ⟨31, 32, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_9 :
    m4hi_01a_odBoxOk 24
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_10 :
    m4hi_01a_odBoxOk 24
      ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_11 :
    m4hi_01a_odBoxOk 24
      ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_12 :
    m4hi_01a_odBoxOk 24
      ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od24_13 :
    m4hi_01a_odBoxOk 24
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od24_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 24
      40 1 25 1 m4hi_01a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od24_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od25_0 :
    m4hi_01a_odBoxOk 25
      ⟨52, 53, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_1 :
    m4hi_01a_odBoxOk 25
      ⟨53, 54, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_2 :
    m4hi_01a_odBoxOk 25
      ⟨27, 28, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_3 :
    m4hi_01a_odBoxOk 25
      ⟨28, 29, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_4 :
    m4hi_01a_odBoxOk 25
      ⟨29, 31, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_5 :
    m4hi_01a_odBoxOk 25
      ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_6 :
    m4hi_01a_odBoxOk 25
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_7 :
    m4hi_01a_odBoxOk 25
      ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od25_8 :
    m4hi_01a_odBoxOk 25
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od25_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 25
      40 1 26 1 m4hi_01a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od26_0 :
    m4hi_01a_odBoxOk 26
      ⟨54, 55, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_1 :
    m4hi_01a_odBoxOk 26
      ⟨55, 56, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_2 :
    m4hi_01a_odBoxOk 26
      ⟨56, 57, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_3 :
    m4hi_01a_odBoxOk 26
      ⟨57, 59, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_4 :
    m4hi_01a_odBoxOk 26
      ⟨59, 61, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_5 :
    m4hi_01a_odBoxOk 26
      ⟨61, 63, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_6 :
    m4hi_01a_odBoxOk 26
      ⟨63, 65, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_7 :
    m4hi_01a_odBoxOk 26
      ⟨65, 67, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_8 :
    m4hi_01a_odBoxOk 26
      ⟨67, 69, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_9 :
    m4hi_01a_odBoxOk 26
      ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_10 :
    m4hi_01a_odBoxOk 26
      ⟨146, 153, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od26_11 :
    m4hi_01a_odBoxOk 26
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od26_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 26
      40 1 27 1 m4hi_01a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od26_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od27_0 :
    m4hi_01a_odBoxOk 27
      ⟨56, 57, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_1 :
    m4hi_01a_odBoxOk 27
      ⟨57, 58, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_2 :
    m4hi_01a_odBoxOk 27
      ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_3 :
    m4hi_01a_odBoxOk 27
      ⟨30, 31, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_4 :
    m4hi_01a_odBoxOk 27
      ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_5 :
    m4hi_01a_odBoxOk 27
      ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_6 :
    m4hi_01a_odBoxOk 27
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od27_7 :
    m4hi_01a_odBoxOk 27
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 27
      40 1 28 1 m4hi_01a_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od28_0 :
    m4hi_01a_odBoxOk 28
      ⟨58, 59, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_1 :
    m4hi_01a_odBoxOk 28
      ⟨59, 60, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_2 :
    m4hi_01a_odBoxOk 28
      ⟨60, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_3 :
    m4hi_01a_odBoxOk 28
      ⟨61, 63, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_4 :
    m4hi_01a_odBoxOk 28
      ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_5 :
    m4hi_01a_odBoxOk 28
      ⟨65, 67, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_6 :
    m4hi_01a_odBoxOk 28
      ⟨67, 69, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_7 :
    m4hi_01a_odBoxOk 28
      ⟨69, 71, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_8 :
    m4hi_01a_odBoxOk 28
      ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_9 :
    m4hi_01a_odBoxOk 28
      ⟨73, 77, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od28_10 :
    m4hi_01a_odBoxOk 28
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od28_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 28
      40 1 29 1 m4hi_01a_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od28_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od29_0 :
    m4hi_01a_odBoxOk 29
      ⟨60, 61, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_1 :
    m4hi_01a_odBoxOk 29
      ⟨61, 62, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_2 :
    m4hi_01a_odBoxOk 29
      ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_3 :
    m4hi_01a_odBoxOk 29
      ⟨32, 33, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_4 :
    m4hi_01a_odBoxOk 29
      ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_5 :
    m4hi_01a_odBoxOk 29
      ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od29_6 :
    m4hi_01a_odBoxOk 29
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od29_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 29
      40 1 30 1 m4hi_01a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_01a_od30_0 :
    m4hi_01a_odBoxOk 30
      ⟨62, 63, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_1 :
    m4hi_01a_odBoxOk 30
      ⟨63, 64, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_2 :
    m4hi_01a_odBoxOk 30
      ⟨32, 33, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_3 :
    m4hi_01a_odBoxOk 30
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_4 :
    m4hi_01a_odBoxOk 30
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_5 :
    m4hi_01a_odBoxOk 30
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_6 :
    m4hi_01a_odBoxOk 30
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_7 :
    m4hi_01a_odBoxOk 30
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_8 :
    m4hi_01a_odBoxOk 30
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_01a_od30_9 :
    m4hi_01a_odBoxOk 30
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_01a_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_pPos m4hi_01a_pNeg m4hi_01a_pPosCol m4hi_01a_pNegCol
      2024 2026 5050 5065 4000 30
      40 1 31 1 m4hi_01a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
