/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 13 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..24]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od17_0 :
    m8b_15bbaba_odBoxOk 17
      ⟨36, 37, 2, 30, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_1 :
    m8b_15bbaba_odBoxOk 17
      ⟨74, 75, 4, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_2 :
    m8b_15bbaba_odBoxOk 17
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_3 :
    m8b_15bbaba_odBoxOk 17
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_4 :
    m8b_15bbaba_odBoxOk 17
      ⟨77, 78, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_5 :
    m8b_15bbaba_odBoxOk 17
      ⟨78, 79, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_6 :
    m8b_15bbaba_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_7 :
    m8b_15bbaba_odBoxOk 17
      ⟨80, 81, 4, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_8 :
    m8b_15bbaba_odBoxOk 17
      ⟨81, 82, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_9 :
    m8b_15bbaba_odBoxOk 17
      ⟨41, 42, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_10 :
    m8b_15bbaba_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_11 :
    m8b_15bbaba_odBoxOk 17
      ⟨43, 44, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_12 :
    m8b_15bbaba_odBoxOk 17
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_13 :
    m8b_15bbaba_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_14 :
    m8b_15bbaba_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_15 :
    m8b_15bbaba_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_16 :
    m8b_15bbaba_odBoxOk 17
      ⟨24, 25, 1, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_17 :
    m8b_15bbaba_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_18 :
    m8b_15bbaba_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_19 :
    m8b_15bbaba_odBoxOk 17
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_20 :
    m8b_15bbaba_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_21 :
    m8b_15bbaba_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_22 :
    m8b_15bbaba_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_23 :
    m8b_15bbaba_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_24 :
    m8b_15bbaba_odBoxOk 17
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_25 :
    m8b_15bbaba_odBoxOk 17
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_26 :
    m8b_15bbaba_odBoxOk 17
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_27 :
    m8b_15bbaba_odBoxOk 17
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_28 :
    m8b_15bbaba_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_29 :
    m8b_15bbaba_odBoxOk 17
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_30 :
    m8b_15bbaba_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od17_31 :
    m8b_15bbaba_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 17
      48 1 18 1 m8b_15bbaba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od17_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od18_0 :
    m8b_15bbaba_odBoxOk 18
      ⟨76, 77, 4, 29, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_1 :
    m8b_15bbaba_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_2 :
    m8b_15bbaba_odBoxOk 18
      ⟨78, 79, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_3 :
    m8b_15bbaba_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_4 :
    m8b_15bbaba_odBoxOk 18
      ⟨40, 41, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_5 :
    m8b_15bbaba_odBoxOk 18
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_6 :
    m8b_15bbaba_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_7 :
    m8b_15bbaba_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_8 :
    m8b_15bbaba_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_9 :
    m8b_15bbaba_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_10 :
    m8b_15bbaba_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_11 :
    m8b_15bbaba_odBoxOk 18
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_12 :
    m8b_15bbaba_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_13 :
    m8b_15bbaba_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_14 :
    m8b_15bbaba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_15 :
    m8b_15bbaba_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_16 :
    m8b_15bbaba_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_17 :
    m8b_15bbaba_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_18 :
    m8b_15bbaba_odBoxOk 18
      ⟨27, 28, 1, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_19 :
    m8b_15bbaba_odBoxOk 18
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_20 :
    m8b_15bbaba_odBoxOk 18
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_21 :
    m8b_15bbaba_odBoxOk 18
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_22 :
    m8b_15bbaba_odBoxOk 18
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_23 :
    m8b_15bbaba_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_24 :
    m8b_15bbaba_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_25 :
    m8b_15bbaba_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_26 :
    m8b_15bbaba_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_27 :
    m8b_15bbaba_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_28 :
    m8b_15bbaba_odBoxOk 18
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_29 :
    m8b_15bbaba_odBoxOk 18
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_30 :
    m8b_15bbaba_odBoxOk 18
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_31 :
    m8b_15bbaba_odBoxOk 18
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_32 :
    m8b_15bbaba_odBoxOk 18
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_33 :
    m8b_15bbaba_odBoxOk 18
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_34 :
    m8b_15bbaba_odBoxOk 18
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_35 :
    m8b_15bbaba_odBoxOk 18
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_36 :
    m8b_15bbaba_odBoxOk 18
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_37 :
    m8b_15bbaba_odBoxOk 18
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od18_38 :
    m8b_15bbaba_odBoxOk 18
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 18
      48 1 19 1 m8b_15bbaba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od18_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od19_0 :
    m8b_15bbaba_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_1 :
    m8b_15bbaba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_2 :
    m8b_15bbaba_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_3 :
    m8b_15bbaba_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_4 :
    m8b_15bbaba_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_5 :
    m8b_15bbaba_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_6 :
    m8b_15bbaba_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_7 :
    m8b_15bbaba_odBoxOk 19
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_8 :
    m8b_15bbaba_odBoxOk 19
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_9 :
    m8b_15bbaba_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_10 :
    m8b_15bbaba_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_11 :
    m8b_15bbaba_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_12 :
    m8b_15bbaba_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_13 :
    m8b_15bbaba_odBoxOk 19
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_14 :
    m8b_15bbaba_odBoxOk 19
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_15 :
    m8b_15bbaba_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_16 :
    m8b_15bbaba_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_17 :
    m8b_15bbaba_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_18 :
    m8b_15bbaba_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_19 :
    m8b_15bbaba_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_20 :
    m8b_15bbaba_odBoxOk 19
      ⟨33, 35, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_21 :
    m8b_15bbaba_odBoxOk 19
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_22 :
    m8b_15bbaba_odBoxOk 19
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_23 :
    m8b_15bbaba_odBoxOk 19
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_24 :
    m8b_15bbaba_odBoxOk 19
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_25 :
    m8b_15bbaba_odBoxOk 19
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od19_26 :
    m8b_15bbaba_odBoxOk 19
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 19
      48 1 20 1 m8b_15bbaba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od19_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od20_0 :
    m8b_15bbaba_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_1 :
    m8b_15bbaba_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_2 :
    m8b_15bbaba_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_3 :
    m8b_15bbaba_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_4 :
    m8b_15bbaba_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_5 :
    m8b_15bbaba_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_6 :
    m8b_15bbaba_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_7 :
    m8b_15bbaba_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_8 :
    m8b_15bbaba_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_9 :
    m8b_15bbaba_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_10 :
    m8b_15bbaba_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_11 :
    m8b_15bbaba_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_12 :
    m8b_15bbaba_odBoxOk 20
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_13 :
    m8b_15bbaba_odBoxOk 20
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_14 :
    m8b_15bbaba_odBoxOk 20
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_15 :
    m8b_15bbaba_odBoxOk 20
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_16 :
    m8b_15bbaba_odBoxOk 20
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_17 :
    m8b_15bbaba_odBoxOk 20
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_18 :
    m8b_15bbaba_odBoxOk 20
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_19 :
    m8b_15bbaba_odBoxOk 20
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_20 :
    m8b_15bbaba_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_21 :
    m8b_15bbaba_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_22 :
    m8b_15bbaba_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_23 :
    m8b_15bbaba_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_24 :
    m8b_15bbaba_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_25 :
    m8b_15bbaba_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_26 :
    m8b_15bbaba_odBoxOk 20
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_27 :
    m8b_15bbaba_odBoxOk 20
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_28 :
    m8b_15bbaba_odBoxOk 20
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_29 :
    m8b_15bbaba_odBoxOk 20
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_30 :
    m8b_15bbaba_odBoxOk 20
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_31 :
    m8b_15bbaba_odBoxOk 20
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od20_32 :
    m8b_15bbaba_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 20
      48 1 21 1 m8b_15bbaba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od20_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od21_0 :
    m8b_15bbaba_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_1 :
    m8b_15bbaba_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_2 :
    m8b_15bbaba_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_3 :
    m8b_15bbaba_odBoxOk 21
      ⟨93, 95, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_4 :
    m8b_15bbaba_odBoxOk 21
      ⟨95, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_5 :
    m8b_15bbaba_odBoxOk 21
      ⟨97, 99, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_6 :
    m8b_15bbaba_odBoxOk 21
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_7 :
    m8b_15bbaba_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_8 :
    m8b_15bbaba_odBoxOk 21
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_9 :
    m8b_15bbaba_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_10 :
    m8b_15bbaba_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_11 :
    m8b_15bbaba_odBoxOk 21
      ⟨109, 113, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_12 :
    m8b_15bbaba_odBoxOk 21
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_13 :
    m8b_15bbaba_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_14 :
    m8b_15bbaba_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_15 :
    m8b_15bbaba_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_16 :
    m8b_15bbaba_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_17 :
    m8b_15bbaba_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_18 :
    m8b_15bbaba_odBoxOk 21
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_19 :
    m8b_15bbaba_odBoxOk 21
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_20 :
    m8b_15bbaba_odBoxOk 21
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_21 :
    m8b_15bbaba_odBoxOk 21
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_22 :
    m8b_15bbaba_odBoxOk 21
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_23 :
    m8b_15bbaba_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od21_24 :
    m8b_15bbaba_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 21
      48 1 22 1 m8b_15bbaba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od21_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od22_0 :
    m8b_15bbaba_odBoxOk 22
      ⟨92, 93, 4, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_1 :
    m8b_15bbaba_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_2 :
    m8b_15bbaba_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_3 :
    m8b_15bbaba_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_4 :
    m8b_15bbaba_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_5 :
    m8b_15bbaba_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_6 :
    m8b_15bbaba_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_7 :
    m8b_15bbaba_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_8 :
    m8b_15bbaba_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_9 :
    m8b_15bbaba_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_10 :
    m8b_15bbaba_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_11 :
    m8b_15bbaba_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_12 :
    m8b_15bbaba_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_13 :
    m8b_15bbaba_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_14 :
    m8b_15bbaba_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_15 :
    m8b_15bbaba_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_16 :
    m8b_15bbaba_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_17 :
    m8b_15bbaba_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_18 :
    m8b_15bbaba_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_19 :
    m8b_15bbaba_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_20 :
    m8b_15bbaba_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_21 :
    m8b_15bbaba_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_22 :
    m8b_15bbaba_odBoxOk 22
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_23 :
    m8b_15bbaba_odBoxOk 22
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_24 :
    m8b_15bbaba_odBoxOk 22
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_25 :
    m8b_15bbaba_odBoxOk 22
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_26 :
    m8b_15bbaba_odBoxOk 22
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_27 :
    m8b_15bbaba_odBoxOk 22
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od22_28 :
    m8b_15bbaba_odBoxOk 22
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 22
      48 1 23 1 m8b_15bbaba_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od22_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od23_0 :
    m8b_15bbaba_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_1 :
    m8b_15bbaba_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_2 :
    m8b_15bbaba_odBoxOk 23
      ⟨99, 101, 4, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_3 :
    m8b_15bbaba_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_4 :
    m8b_15bbaba_odBoxOk 23
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_5 :
    m8b_15bbaba_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_6 :
    m8b_15bbaba_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_7 :
    m8b_15bbaba_odBoxOk 23
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_8 :
    m8b_15bbaba_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_9 :
    m8b_15bbaba_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_10 :
    m8b_15bbaba_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_11 :
    m8b_15bbaba_odBoxOk 23
      ⟨117, 121, 4, 19, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_12 :
    m8b_15bbaba_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_13 :
    m8b_15bbaba_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_14 :
    m8b_15bbaba_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_15 :
    m8b_15bbaba_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_16 :
    m8b_15bbaba_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_17 :
    m8b_15bbaba_odBoxOk 23
      ⟨141, 149, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_18 :
    m8b_15bbaba_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_19 :
    m8b_15bbaba_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_20 :
    m8b_15bbaba_odBoxOk 23
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_21 :
    m8b_15bbaba_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od23_22 :
    m8b_15bbaba_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 23
      48 1 24 1 m8b_15bbaba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od23_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od24_0 :
    m8b_15bbaba_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_1 :
    m8b_15bbaba_odBoxOk 24
      ⟨51, 52, 2, 23, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_2 :
    m8b_15bbaba_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_3 :
    m8b_15bbaba_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_4 :
    m8b_15bbaba_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_5 :
    m8b_15bbaba_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_6 :
    m8b_15bbaba_odBoxOk 24
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_7 :
    m8b_15bbaba_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_8 :
    m8b_15bbaba_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_9 :
    m8b_15bbaba_odBoxOk 24
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_10 :
    m8b_15bbaba_odBoxOk 24
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_11 :
    m8b_15bbaba_odBoxOk 24
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_12 :
    m8b_15bbaba_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_13 :
    m8b_15bbaba_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_14 :
    m8b_15bbaba_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_15 :
    m8b_15bbaba_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_16 :
    m8b_15bbaba_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_17 :
    m8b_15bbaba_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_18 :
    m8b_15bbaba_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_19 :
    m8b_15bbaba_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_20 :
    m8b_15bbaba_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_21 :
    m8b_15bbaba_odBoxOk 24
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_22 :
    m8b_15bbaba_odBoxOk 24
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_23 :
    m8b_15bbaba_odBoxOk 24
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_24 :
    m8b_15bbaba_odBoxOk 24
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od24_25 :
    m8b_15bbaba_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 24
      48 1 25 1 m8b_15bbaba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od24_25 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
