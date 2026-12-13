/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 13 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..19]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od16_0 :
    m7bbsl_00a_odBoxOk 16
      ⟨68, 69, 4, 31, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_1 :
    m7bbsl_00a_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_2 :
    m7bbsl_00a_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_3 :
    m7bbsl_00a_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_4 :
    m7bbsl_00a_odBoxOk 16
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_5 :
    m7bbsl_00a_odBoxOk 16
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_6 :
    m7bbsl_00a_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_7 :
    m7bbsl_00a_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_8 :
    m7bbsl_00a_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_9 :
    m7bbsl_00a_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_10 :
    m7bbsl_00a_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_11 :
    m7bbsl_00a_odBoxOk 16
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_12 :
    m7bbsl_00a_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_13 :
    m7bbsl_00a_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_14 :
    m7bbsl_00a_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_15 :
    m7bbsl_00a_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_16 :
    m7bbsl_00a_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_17 :
    m7bbsl_00a_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_18 :
    m7bbsl_00a_odBoxOk 16
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_19 :
    m7bbsl_00a_odBoxOk 16
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_20 :
    m7bbsl_00a_odBoxOk 16
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_21 :
    m7bbsl_00a_odBoxOk 16
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_22 :
    m7bbsl_00a_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_23 :
    m7bbsl_00a_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_24 :
    m7bbsl_00a_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_25 :
    m7bbsl_00a_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_26 :
    m7bbsl_00a_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_27 :
    m7bbsl_00a_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_28 :
    m7bbsl_00a_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_29 :
    m7bbsl_00a_odBoxOk 16
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_30 :
    m7bbsl_00a_odBoxOk 16
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_31 :
    m7bbsl_00a_odBoxOk 16
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_32 :
    m7bbsl_00a_odBoxOk 16
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_33 :
    m7bbsl_00a_odBoxOk 16
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_34 :
    m7bbsl_00a_odBoxOk 16
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_35 :
    m7bbsl_00a_odBoxOk 16
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_36 :
    m7bbsl_00a_odBoxOk 16
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_37 :
    m7bbsl_00a_odBoxOk 16
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_38 :
    m7bbsl_00a_odBoxOk 16
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od16_39 :
    m7bbsl_00a_odBoxOk 16
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 16
      48 1 17 1 m7bbsl_00a_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od16_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od17_0 :
    m7bbsl_00a_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_1 :
    m7bbsl_00a_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_2 :
    m7bbsl_00a_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_3 :
    m7bbsl_00a_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_4 :
    m7bbsl_00a_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_5 :
    m7bbsl_00a_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_6 :
    m7bbsl_00a_odBoxOk 17
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_7 :
    m7bbsl_00a_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_8 :
    m7bbsl_00a_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_9 :
    m7bbsl_00a_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_10 :
    m7bbsl_00a_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_11 :
    m7bbsl_00a_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_12 :
    m7bbsl_00a_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_13 :
    m7bbsl_00a_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_14 :
    m7bbsl_00a_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_15 :
    m7bbsl_00a_odBoxOk 17
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_16 :
    m7bbsl_00a_odBoxOk 17
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_17 :
    m7bbsl_00a_odBoxOk 17
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_18 :
    m7bbsl_00a_odBoxOk 17
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_19 :
    m7bbsl_00a_odBoxOk 17
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_20 :
    m7bbsl_00a_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_21 :
    m7bbsl_00a_odBoxOk 17
      ⟨27, 28, 1, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_22 :
    m7bbsl_00a_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_23 :
    m7bbsl_00a_odBoxOk 17
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_24 :
    m7bbsl_00a_odBoxOk 17
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_25 :
    m7bbsl_00a_odBoxOk 17
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_26 :
    m7bbsl_00a_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_27 :
    m7bbsl_00a_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_28 :
    m7bbsl_00a_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_29 :
    m7bbsl_00a_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_30 :
    m7bbsl_00a_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_31 :
    m7bbsl_00a_odBoxOk 17
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_32 :
    m7bbsl_00a_odBoxOk 17
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_33 :
    m7bbsl_00a_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_34 :
    m7bbsl_00a_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_35 :
    m7bbsl_00a_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od17_36 :
    m7bbsl_00a_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 17
      48 1 18 1 m7bbsl_00a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od17_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od18_0 :
    m7bbsl_00a_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_1 :
    m7bbsl_00a_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_2 :
    m7bbsl_00a_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_3 :
    m7bbsl_00a_odBoxOk 18
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_4 :
    m7bbsl_00a_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_5 :
    m7bbsl_00a_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_6 :
    m7bbsl_00a_odBoxOk 18
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_7 :
    m7bbsl_00a_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_8 :
    m7bbsl_00a_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_9 :
    m7bbsl_00a_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_10 :
    m7bbsl_00a_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_11 :
    m7bbsl_00a_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_12 :
    m7bbsl_00a_odBoxOk 18
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_13 :
    m7bbsl_00a_odBoxOk 18
      ⟨101, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_14 :
    m7bbsl_00a_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_15 :
    m7bbsl_00a_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_16 :
    m7bbsl_00a_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_17 :
    m7bbsl_00a_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_18 :
    m7bbsl_00a_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_19 :
    m7bbsl_00a_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_20 :
    m7bbsl_00a_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_21 :
    m7bbsl_00a_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_22 :
    m7bbsl_00a_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_23 :
    m7bbsl_00a_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_24 :
    m7bbsl_00a_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_25 :
    m7bbsl_00a_odBoxOk 18
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_26 :
    m7bbsl_00a_odBoxOk 18
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_27 :
    m7bbsl_00a_odBoxOk 18
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_28 :
    m7bbsl_00a_odBoxOk 18
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_29 :
    m7bbsl_00a_odBoxOk 18
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_30 :
    m7bbsl_00a_odBoxOk 18
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_31 :
    m7bbsl_00a_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_32 :
    m7bbsl_00a_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od18_33 :
    m7bbsl_00a_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 18
      48 1 19 1 m7bbsl_00a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od18_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od19_0 :
    m7bbsl_00a_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_1 :
    m7bbsl_00a_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_2 :
    m7bbsl_00a_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_3 :
    m7bbsl_00a_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_4 :
    m7bbsl_00a_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_5 :
    m7bbsl_00a_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_6 :
    m7bbsl_00a_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_7 :
    m7bbsl_00a_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_8 :
    m7bbsl_00a_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_9 :
    m7bbsl_00a_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_10 :
    m7bbsl_00a_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_11 :
    m7bbsl_00a_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_12 :
    m7bbsl_00a_odBoxOk 19
      ⟨51, 52, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_13 :
    m7bbsl_00a_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_14 :
    m7bbsl_00a_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_15 :
    m7bbsl_00a_odBoxOk 19
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_16 :
    m7bbsl_00a_odBoxOk 19
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_17 :
    m7bbsl_00a_odBoxOk 19
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_18 :
    m7bbsl_00a_odBoxOk 19
      ⟨57, 59, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_19 :
    m7bbsl_00a_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_20 :
    m7bbsl_00a_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_21 :
    m7bbsl_00a_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_22 :
    m7bbsl_00a_odBoxOk 19
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_23 :
    m7bbsl_00a_odBoxOk 19
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_24 :
    m7bbsl_00a_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_25 :
    m7bbsl_00a_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_26 :
    m7bbsl_00a_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_27 :
    m7bbsl_00a_odBoxOk 19
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_28 :
    m7bbsl_00a_odBoxOk 19
      ⟨77, 81, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_29 :
    m7bbsl_00a_odBoxOk 19
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_30 :
    m7bbsl_00a_odBoxOk 19
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_31 :
    m7bbsl_00a_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od19_32 :
    m7bbsl_00a_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 19
      48 1 20 1 m7bbsl_00a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od19_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
