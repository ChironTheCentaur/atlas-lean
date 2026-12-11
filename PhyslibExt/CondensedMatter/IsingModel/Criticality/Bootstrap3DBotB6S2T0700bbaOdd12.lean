/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 12 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..28]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od17_0 :
    b6s2t7_00bba_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_1 :
    b6s2t7_00bba_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_2 :
    b6s2t7_00bba_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_3 :
    b6s2t7_00bba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_4 :
    b6s2t7_00bba_odBoxOk 17
      ⟨38, 39, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_5 :
    b6s2t7_00bba_odBoxOk 17
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_6 :
    b6s2t7_00bba_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_7 :
    b6s2t7_00bba_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_8 :
    b6s2t7_00bba_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_9 :
    b6s2t7_00bba_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_10 :
    b6s2t7_00bba_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_11 :
    b6s2t7_00bba_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_12 :
    b6s2t7_00bba_odBoxOk 17
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_13 :
    b6s2t7_00bba_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_14 :
    b6s2t7_00bba_odBoxOk 17
      ⟨24, 25, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_15 :
    b6s2t7_00bba_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_16 :
    b6s2t7_00bba_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_17 :
    b6s2t7_00bba_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_18 :
    b6s2t7_00bba_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_19 :
    b6s2t7_00bba_odBoxOk 17
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_20 :
    b6s2t7_00bba_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_21 :
    b6s2t7_00bba_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_22 :
    b6s2t7_00bba_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_23 :
    b6s2t7_00bba_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_24 :
    b6s2t7_00bba_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_25 :
    b6s2t7_00bba_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_26 :
    b6s2t7_00bba_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_27 :
    b6s2t7_00bba_odBoxOk 17
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_28 :
    b6s2t7_00bba_odBoxOk 17
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_29 :
    b6s2t7_00bba_odBoxOk 17
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_30 :
    b6s2t7_00bba_odBoxOk 17
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_31 :
    b6s2t7_00bba_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od17_32 :
    b6s2t7_00bba_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 17
      48 1 18 1 b6s2t7_00bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od17_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od18_0 :
    b6s2t7_00bba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_1 :
    b6s2t7_00bba_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_2 :
    b6s2t7_00bba_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_3 :
    b6s2t7_00bba_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_4 :
    b6s2t7_00bba_odBoxOk 18
      ⟨40, 41, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_5 :
    b6s2t7_00bba_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_6 :
    b6s2t7_00bba_odBoxOk 18
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_7 :
    b6s2t7_00bba_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_8 :
    b6s2t7_00bba_odBoxOk 18
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_9 :
    b6s2t7_00bba_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_10 :
    b6s2t7_00bba_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_11 :
    b6s2t7_00bba_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_12 :
    b6s2t7_00bba_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_13 :
    b6s2t7_00bba_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_14 :
    b6s2t7_00bba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_15 :
    b6s2t7_00bba_odBoxOk 18
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_16 :
    b6s2t7_00bba_odBoxOk 18
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_17 :
    b6s2t7_00bba_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_18 :
    b6s2t7_00bba_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_19 :
    b6s2t7_00bba_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_20 :
    b6s2t7_00bba_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_21 :
    b6s2t7_00bba_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_22 :
    b6s2t7_00bba_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_23 :
    b6s2t7_00bba_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_24 :
    b6s2t7_00bba_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_25 :
    b6s2t7_00bba_odBoxOk 18
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_26 :
    b6s2t7_00bba_odBoxOk 18
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_27 :
    b6s2t7_00bba_odBoxOk 18
      ⟨75, 79, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_28 :
    b6s2t7_00bba_odBoxOk 18
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_29 :
    b6s2t7_00bba_odBoxOk 18
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_30 :
    b6s2t7_00bba_odBoxOk 18
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od18_31 :
    b6s2t7_00bba_odBoxOk 18
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 18
      48 1 19 1 b6s2t7_00bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od18_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od19_0 :
    b6s2t7_00bba_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_1 :
    b6s2t7_00bba_odBoxOk 19
      ⟨81, 83, 4, 28, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_2 :
    b6s2t7_00bba_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_3 :
    b6s2t7_00bba_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_4 :
    b6s2t7_00bba_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_5 :
    b6s2t7_00bba_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_6 :
    b6s2t7_00bba_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_7 :
    b6s2t7_00bba_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_8 :
    b6s2t7_00bba_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_9 :
    b6s2t7_00bba_odBoxOk 19
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_10 :
    b6s2t7_00bba_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_11 :
    b6s2t7_00bba_odBoxOk 19
      ⟨101, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_12 :
    b6s2t7_00bba_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_13 :
    b6s2t7_00bba_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_14 :
    b6s2t7_00bba_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_15 :
    b6s2t7_00bba_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_16 :
    b6s2t7_00bba_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_17 :
    b6s2t7_00bba_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_18 :
    b6s2t7_00bba_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_19 :
    b6s2t7_00bba_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_20 :
    b6s2t7_00bba_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_21 :
    b6s2t7_00bba_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_22 :
    b6s2t7_00bba_odBoxOk 19
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_23 :
    b6s2t7_00bba_odBoxOk 19
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_24 :
    b6s2t7_00bba_odBoxOk 19
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_25 :
    b6s2t7_00bba_odBoxOk 19
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_26 :
    b6s2t7_00bba_odBoxOk 19
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_27 :
    b6s2t7_00bba_odBoxOk 19
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_28 :
    b6s2t7_00bba_odBoxOk 19
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od19_29 :
    b6s2t7_00bba_odBoxOk 19
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 19
      48 1 20 1 b6s2t7_00bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od19_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od20_0 :
    b6s2t7_00bba_odBoxOk 20
      ⟨84, 85, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_1 :
    b6s2t7_00bba_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_2 :
    b6s2t7_00bba_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_3 :
    b6s2t7_00bba_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_4 :
    b6s2t7_00bba_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_5 :
    b6s2t7_00bba_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_6 :
    b6s2t7_00bba_odBoxOk 20
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_7 :
    b6s2t7_00bba_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_8 :
    b6s2t7_00bba_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_9 :
    b6s2t7_00bba_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_10 :
    b6s2t7_00bba_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_11 :
    b6s2t7_00bba_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_12 :
    b6s2t7_00bba_odBoxOk 20
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_13 :
    b6s2t7_00bba_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_14 :
    b6s2t7_00bba_odBoxOk 20
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_15 :
    b6s2t7_00bba_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_16 :
    b6s2t7_00bba_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_17 :
    b6s2t7_00bba_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_18 :
    b6s2t7_00bba_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_19 :
    b6s2t7_00bba_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_20 :
    b6s2t7_00bba_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_21 :
    b6s2t7_00bba_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_22 :
    b6s2t7_00bba_odBoxOk 20
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_23 :
    b6s2t7_00bba_odBoxOk 20
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_24 :
    b6s2t7_00bba_odBoxOk 20
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_25 :
    b6s2t7_00bba_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_26 :
    b6s2t7_00bba_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_27 :
    b6s2t7_00bba_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od20_28 :
    b6s2t7_00bba_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 20
      48 1 21 1 b6s2t7_00bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od20_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od21_0 :
    b6s2t7_00bba_odBoxOk 21
      ⟨44, 45, 2, 26, 12, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_1 :
    b6s2t7_00bba_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_2 :
    b6s2t7_00bba_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_3 :
    b6s2t7_00bba_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_4 :
    b6s2t7_00bba_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_5 :
    b6s2t7_00bba_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_6 :
    b6s2t7_00bba_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_7 :
    b6s2t7_00bba_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_8 :
    b6s2t7_00bba_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_9 :
    b6s2t7_00bba_odBoxOk 21
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_10 :
    b6s2t7_00bba_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_11 :
    b6s2t7_00bba_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_12 :
    b6s2t7_00bba_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_13 :
    b6s2t7_00bba_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_14 :
    b6s2t7_00bba_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_15 :
    b6s2t7_00bba_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_16 :
    b6s2t7_00bba_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_17 :
    b6s2t7_00bba_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_18 :
    b6s2t7_00bba_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_19 :
    b6s2t7_00bba_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_20 :
    b6s2t7_00bba_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_21 :
    b6s2t7_00bba_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_22 :
    b6s2t7_00bba_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_23 :
    b6s2t7_00bba_odBoxOk 21
      ⟨161, 169, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_24 :
    b6s2t7_00bba_odBoxOk 21
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_25 :
    b6s2t7_00bba_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od21_26 :
    b6s2t7_00bba_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 21
      48 1 22 1 b6s2t7_00bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od21_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od22_0 :
    b6s2t7_00bba_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_1 :
    b6s2t7_00bba_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_2 :
    b6s2t7_00bba_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_3 :
    b6s2t7_00bba_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_4 :
    b6s2t7_00bba_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_5 :
    b6s2t7_00bba_odBoxOk 22
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_6 :
    b6s2t7_00bba_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_7 :
    b6s2t7_00bba_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_8 :
    b6s2t7_00bba_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_9 :
    b6s2t7_00bba_odBoxOk 22
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_10 :
    b6s2t7_00bba_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_11 :
    b6s2t7_00bba_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_12 :
    b6s2t7_00bba_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_13 :
    b6s2t7_00bba_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_14 :
    b6s2t7_00bba_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_15 :
    b6s2t7_00bba_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_16 :
    b6s2t7_00bba_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_17 :
    b6s2t7_00bba_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_18 :
    b6s2t7_00bba_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_19 :
    b6s2t7_00bba_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_20 :
    b6s2t7_00bba_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_21 :
    b6s2t7_00bba_odBoxOk 22
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_22 :
    b6s2t7_00bba_odBoxOk 22
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_23 :
    b6s2t7_00bba_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_24 :
    b6s2t7_00bba_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od22_25 :
    b6s2t7_00bba_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 22
      48 1 23 1 b6s2t7_00bba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od22_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od23_0 :
    b6s2t7_00bba_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_1 :
    b6s2t7_00bba_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_2 :
    b6s2t7_00bba_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_3 :
    b6s2t7_00bba_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_4 :
    b6s2t7_00bba_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_5 :
    b6s2t7_00bba_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_6 :
    b6s2t7_00bba_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_7 :
    b6s2t7_00bba_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_8 :
    b6s2t7_00bba_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_9 :
    b6s2t7_00bba_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_10 :
    b6s2t7_00bba_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_11 :
    b6s2t7_00bba_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_12 :
    b6s2t7_00bba_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_13 :
    b6s2t7_00bba_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_14 :
    b6s2t7_00bba_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_15 :
    b6s2t7_00bba_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_16 :
    b6s2t7_00bba_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_17 :
    b6s2t7_00bba_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_18 :
    b6s2t7_00bba_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_19 :
    b6s2t7_00bba_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_20 :
    b6s2t7_00bba_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_21 :
    b6s2t7_00bba_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_22 :
    b6s2t7_00bba_odBoxOk 23
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_23 :
    b6s2t7_00bba_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od23_24 :
    b6s2t7_00bba_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 23
      48 1 24 1 b6s2t7_00bba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od23_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od24_0 :
    b6s2t7_00bba_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_1 :
    b6s2t7_00bba_odBoxOk 24
      ⟨102, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_2 :
    b6s2t7_00bba_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_3 :
    b6s2t7_00bba_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_4 :
    b6s2t7_00bba_odBoxOk 24
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_5 :
    b6s2t7_00bba_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_6 :
    b6s2t7_00bba_odBoxOk 24
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_7 :
    b6s2t7_00bba_odBoxOk 24
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_8 :
    b6s2t7_00bba_odBoxOk 24
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_9 :
    b6s2t7_00bba_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_10 :
    b6s2t7_00bba_odBoxOk 24
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_11 :
    b6s2t7_00bba_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_12 :
    b6s2t7_00bba_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_13 :
    b6s2t7_00bba_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_14 :
    b6s2t7_00bba_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_15 :
    b6s2t7_00bba_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_16 :
    b6s2t7_00bba_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_17 :
    b6s2t7_00bba_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_18 :
    b6s2t7_00bba_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_19 :
    b6s2t7_00bba_odBoxOk 24
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_20 :
    b6s2t7_00bba_odBoxOk 24
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_21 :
    b6s2t7_00bba_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od24_22 :
    b6s2t7_00bba_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 24
      48 1 25 1 b6s2t7_00bba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od24_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od25_0 :
    b6s2t7_00bba_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_1 :
    b6s2t7_00bba_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_2 :
    b6s2t7_00bba_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_3 :
    b6s2t7_00bba_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_4 :
    b6s2t7_00bba_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_5 :
    b6s2t7_00bba_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_6 :
    b6s2t7_00bba_odBoxOk 25
      ⟨115, 119, 4, 20, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_7 :
    b6s2t7_00bba_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_8 :
    b6s2t7_00bba_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_9 :
    b6s2t7_00bba_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_10 :
    b6s2t7_00bba_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_11 :
    b6s2t7_00bba_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_12 :
    b6s2t7_00bba_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_13 :
    b6s2t7_00bba_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_14 :
    b6s2t7_00bba_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_15 :
    b6s2t7_00bba_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_16 :
    b6s2t7_00bba_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_17 :
    b6s2t7_00bba_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_18 :
    b6s2t7_00bba_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_19 :
    b6s2t7_00bba_odBoxOk 25
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_20 :
    b6s2t7_00bba_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_21 :
    b6s2t7_00bba_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od25_22 :
    b6s2t7_00bba_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 25
      48 1 26 1 b6s2t7_00bba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od26_0 :
    b6s2t7_00bba_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_1 :
    b6s2t7_00bba_odBoxOk 26
      ⟨55, 56, 2, 21, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_2 :
    b6s2t7_00bba_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_3 :
    b6s2t7_00bba_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_4 :
    b6s2t7_00bba_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_5 :
    b6s2t7_00bba_odBoxOk 26
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_6 :
    b6s2t7_00bba_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_7 :
    b6s2t7_00bba_odBoxOk 26
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_8 :
    b6s2t7_00bba_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_9 :
    b6s2t7_00bba_odBoxOk 26
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_10 :
    b6s2t7_00bba_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_11 :
    b6s2t7_00bba_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_12 :
    b6s2t7_00bba_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_13 :
    b6s2t7_00bba_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_14 :
    b6s2t7_00bba_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_15 :
    b6s2t7_00bba_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_16 :
    b6s2t7_00bba_odBoxOk 26
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_17 :
    b6s2t7_00bba_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_18 :
    b6s2t7_00bba_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od26_19 :
    b6s2t7_00bba_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 26
      48 1 27 1 b6s2t7_00bba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od26_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od27_0 :
    b6s2t7_00bba_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_1 :
    b6s2t7_00bba_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_2 :
    b6s2t7_00bba_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_3 :
    b6s2t7_00bba_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_4 :
    b6s2t7_00bba_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_5 :
    b6s2t7_00bba_odBoxOk 27
      ⟨121, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_6 :
    b6s2t7_00bba_odBoxOk 27
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_7 :
    b6s2t7_00bba_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_8 :
    b6s2t7_00bba_odBoxOk 27
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_9 :
    b6s2t7_00bba_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_10 :
    b6s2t7_00bba_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_11 :
    b6s2t7_00bba_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_12 :
    b6s2t7_00bba_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_13 :
    b6s2t7_00bba_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_14 :
    b6s2t7_00bba_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_15 :
    b6s2t7_00bba_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_16 :
    b6s2t7_00bba_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_17 :
    b6s2t7_00bba_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_18 :
    b6s2t7_00bba_odBoxOk 27
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_19 :
    b6s2t7_00bba_odBoxOk 27
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od27_20 :
    b6s2t7_00bba_odBoxOk 27
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 27
      48 1 28 1 b6s2t7_00bba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6s2t7_00bba_od28_0 :
    b6s2t7_00bba_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_1 :
    b6s2t7_00bba_odBoxOk 28
      ⟨59, 60, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_2 :
    b6s2t7_00bba_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_3 :
    b6s2t7_00bba_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_4 :
    b6s2t7_00bba_odBoxOk 28
      ⟨31, 32, 1, 17, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_5 :
    b6s2t7_00bba_odBoxOk 28
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_6 :
    b6s2t7_00bba_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_7 :
    b6s2t7_00bba_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_8 :
    b6s2t7_00bba_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_9 :
    b6s2t7_00bba_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_10 :
    b6s2t7_00bba_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_11 :
    b6s2t7_00bba_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_12 :
    b6s2t7_00bba_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_13 :
    b6s2t7_00bba_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_14 :
    b6s2t7_00bba_odBoxOk 28
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_15 :
    b6s2t7_00bba_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_16 :
    b6s2t7_00bba_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od28_17 :
    b6s2t7_00bba_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6s2t7_00bba_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 28
      48 1 29 1 b6s2t7_00bba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od28_17 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
