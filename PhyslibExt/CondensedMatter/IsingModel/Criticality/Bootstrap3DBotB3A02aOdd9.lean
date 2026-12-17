/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A02aCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5184]x[1.212,1.215]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..14]` for `b3a_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_02a_od10_0 :
    b3a_02a_odBoxOk 10
      ⟨44, 45, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_1 :
    b3a_02a_odBoxOk 10
      ⟨45, 46, 4, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_2 :
    b3a_02a_odBoxOk 10
      ⟨46, 47, 4, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_3 :
    b3a_02a_odBoxOk 10
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_4 :
    b3a_02a_odBoxOk 10
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_5 :
    b3a_02a_odBoxOk 10
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_6 :
    b3a_02a_odBoxOk 10
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_7 :
    b3a_02a_odBoxOk 10
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_8 :
    b3a_02a_odBoxOk 10
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_9 :
    b3a_02a_odBoxOk 10
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_10 :
    b3a_02a_odBoxOk 10
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_11 :
    b3a_02a_odBoxOk 10
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_12 :
    b3a_02a_odBoxOk 10
      ⟨28, 29, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_13 :
    b3a_02a_odBoxOk 10
      ⟨29, 30, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_14 :
    b3a_02a_odBoxOk 10
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_15 :
    b3a_02a_odBoxOk 10
      ⟨31, 32, 2, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_16 :
    b3a_02a_odBoxOk 10
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_17 :
    b3a_02a_odBoxOk 10
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_18 :
    b3a_02a_odBoxOk 10
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_19 :
    b3a_02a_odBoxOk 10
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_20 :
    b3a_02a_odBoxOk 10
      ⟨18, 19, 1, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_21 :
    b3a_02a_odBoxOk 10
      ⟨19, 20, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_22 :
    b3a_02a_odBoxOk 10
      ⟨20, 21, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_23 :
    b3a_02a_odBoxOk 10
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_24 :
    b3a_02a_odBoxOk 10
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_25 :
    b3a_02a_odBoxOk 10
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_26 :
    b3a_02a_odBoxOk 10
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_27 :
    b3a_02a_odBoxOk 10
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_28 :
    b3a_02a_odBoxOk 10
      ⟨26, 28, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_29 :
    b3a_02a_odBoxOk 10
      ⟨28, 30, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_30 :
    b3a_02a_odBoxOk 10
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_31 :
    b3a_02a_odBoxOk 10
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_32 :
    b3a_02a_odBoxOk 10
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_33 :
    b3a_02a_odBoxOk 10
      ⟨36, 38, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_34 :
    b3a_02a_odBoxOk 10
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_35 :
    b3a_02a_odBoxOk 10
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_36 :
    b3a_02a_odBoxOk 10
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od10_37 :
    b3a_02a_odBoxOk 10
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 10
      48 1 11 1 b3a_02a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od10_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_02a_od11_0 :
    b3a_02a_odBoxOk 11
      ⟨48, 49, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_1 :
    b3a_02a_odBoxOk 11
      ⟨49, 50, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_2 :
    b3a_02a_odBoxOk 11
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_3 :
    b3a_02a_odBoxOk 11
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_4 :
    b3a_02a_odBoxOk 11
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_5 :
    b3a_02a_odBoxOk 11
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_6 :
    b3a_02a_odBoxOk 11
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_7 :
    b3a_02a_odBoxOk 11
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_8 :
    b3a_02a_odBoxOk 11
      ⟨28, 29, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_9 :
    b3a_02a_odBoxOk 11
      ⟨29, 30, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_10 :
    b3a_02a_odBoxOk 11
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_11 :
    b3a_02a_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_12 :
    b3a_02a_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_13 :
    b3a_02a_odBoxOk 11
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_14 :
    b3a_02a_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_15 :
    b3a_02a_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_16 :
    b3a_02a_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_17 :
    b3a_02a_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_18 :
    b3a_02a_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_19 :
    b3a_02a_odBoxOk 11
      ⟨39, 41, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_20 :
    b3a_02a_odBoxOk 11
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_21 :
    b3a_02a_odBoxOk 11
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_22 :
    b3a_02a_odBoxOk 11
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_23 :
    b3a_02a_odBoxOk 11
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_24 :
    b3a_02a_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_25 :
    b3a_02a_odBoxOk 11
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_26 :
    b3a_02a_odBoxOk 11
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_27 :
    b3a_02a_odBoxOk 11
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_28 :
    b3a_02a_odBoxOk 11
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_29 :
    b3a_02a_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_30 :
    b3a_02a_odBoxOk 11
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_31 :
    b3a_02a_odBoxOk 11
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_32 :
    b3a_02a_odBoxOk 11
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_33 :
    b3a_02a_odBoxOk 11
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_34 :
    b3a_02a_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_35 :
    b3a_02a_odBoxOk 11
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_36 :
    b3a_02a_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_37 :
    b3a_02a_odBoxOk 11
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od11_38 :
    b3a_02a_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 11
      48 1 12 1 b3a_02a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od11_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_02a_od12_0 :
    b3a_02a_odBoxOk 12
      ⟨52, 53, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_1 :
    b3a_02a_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_2 :
    b3a_02a_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_3 :
    b3a_02a_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_4 :
    b3a_02a_odBoxOk 12
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_5 :
    b3a_02a_odBoxOk 12
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_6 :
    b3a_02a_odBoxOk 12
      ⟨29, 30, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_7 :
    b3a_02a_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_8 :
    b3a_02a_odBoxOk 12
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_9 :
    b3a_02a_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_10 :
    b3a_02a_odBoxOk 12
      ⟨33, 34, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_11 :
    b3a_02a_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_12 :
    b3a_02a_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_13 :
    b3a_02a_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_14 :
    b3a_02a_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_15 :
    b3a_02a_odBoxOk 12
      ⟨19, 20, 1, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_16 :
    b3a_02a_odBoxOk 12
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_17 :
    b3a_02a_odBoxOk 12
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_18 :
    b3a_02a_odBoxOk 12
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_19 :
    b3a_02a_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_20 :
    b3a_02a_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_21 :
    b3a_02a_odBoxOk 12
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_22 :
    b3a_02a_odBoxOk 12
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_23 :
    b3a_02a_odBoxOk 12
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_24 :
    b3a_02a_odBoxOk 12
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_25 :
    b3a_02a_odBoxOk 12
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_26 :
    b3a_02a_odBoxOk 12
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_27 :
    b3a_02a_odBoxOk 12
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_28 :
    b3a_02a_odBoxOk 12
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_29 :
    b3a_02a_odBoxOk 12
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_30 :
    b3a_02a_odBoxOk 12
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_31 :
    b3a_02a_odBoxOk 12
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od12_32 :
    b3a_02a_odBoxOk 12
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 12
      48 1 13 1 b3a_02a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od12_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_02a_od13_0 :
    b3a_02a_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_1 :
    b3a_02a_odBoxOk 13
      ⟨57, 59, 4, 34, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_2 :
    b3a_02a_odBoxOk 13
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_3 :
    b3a_02a_odBoxOk 13
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_4 :
    b3a_02a_odBoxOk 13
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_5 :
    b3a_02a_odBoxOk 13
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_6 :
    b3a_02a_odBoxOk 13
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_7 :
    b3a_02a_odBoxOk 13
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_8 :
    b3a_02a_odBoxOk 13
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_9 :
    b3a_02a_odBoxOk 13
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_10 :
    b3a_02a_odBoxOk 13
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_11 :
    b3a_02a_odBoxOk 13
      ⟨77, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_12 :
    b3a_02a_odBoxOk 13
      ⟨81, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_13 :
    b3a_02a_odBoxOk 13
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_14 :
    b3a_02a_odBoxOk 13
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_15 :
    b3a_02a_odBoxOk 13
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_16 :
    b3a_02a_odBoxOk 13
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_17 :
    b3a_02a_odBoxOk 13
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_18 :
    b3a_02a_odBoxOk 13
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_19 :
    b3a_02a_odBoxOk 13
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_20 :
    b3a_02a_odBoxOk 13
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_21 :
    b3a_02a_odBoxOk 13
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_22 :
    b3a_02a_odBoxOk 13
      ⟨121, 129, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_23 :
    b3a_02a_odBoxOk 13
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_24 :
    b3a_02a_odBoxOk 13
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_25 :
    b3a_02a_odBoxOk 13
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_26 :
    b3a_02a_odBoxOk 13
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_27 :
    b3a_02a_odBoxOk 13
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_28 :
    b3a_02a_odBoxOk 13
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_29 :
    b3a_02a_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od13_30 :
    b3a_02a_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02a_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 13
      48 1 14 1 b3a_02a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_02a_od14_0 :
    b3a_02a_odBoxOk 14
      ⟨30, 31, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_1 :
    b3a_02a_odBoxOk 14
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_2 :
    b3a_02a_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_3 :
    b3a_02a_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_4 :
    b3a_02a_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_5 :
    b3a_02a_odBoxOk 14
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_6 :
    b3a_02a_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_7 :
    b3a_02a_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_8 :
    b3a_02a_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_9 :
    b3a_02a_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_10 :
    b3a_02a_odBoxOk 14
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_11 :
    b3a_02a_odBoxOk 14
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_12 :
    b3a_02a_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_13 :
    b3a_02a_odBoxOk 14
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_14 :
    b3a_02a_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_15 :
    b3a_02a_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_16 :
    b3a_02a_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_17 :
    b3a_02a_odBoxOk 14
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_18 :
    b3a_02a_odBoxOk 14
      ⟨111, 119, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_19 :
    b3a_02a_odBoxOk 14
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_20 :
    b3a_02a_odBoxOk 14
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_21 :
    b3a_02a_odBoxOk 14
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_22 :
    b3a_02a_odBoxOk 14
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_23 :
    b3a_02a_odBoxOk 14
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_24 :
    b3a_02a_odBoxOk 14
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_25 :
    b3a_02a_odBoxOk 14
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_26 :
    b3a_02a_odBoxOk 14
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_02a_od14_27 :
    b3a_02a_odBoxOk 14
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_02a_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_02a_pPos b3a_02a_pNeg b3a_02a_pPosCol b3a_02a_pNegCol
      2585 2592 6060 6075 5000 14
      48 1 15 1 b3a_02a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_02a_od14_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
