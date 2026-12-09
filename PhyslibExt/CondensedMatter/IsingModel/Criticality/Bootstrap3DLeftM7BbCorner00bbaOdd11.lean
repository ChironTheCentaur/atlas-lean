/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.51425,0.515]x[1.355625,1.356562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m7bbco_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00bba_od12_0 :
    m7bbco_00bba_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_1 :
    m7bbco_00bba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_2 :
    m7bbco_00bba_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_3 :
    m7bbco_00bba_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_4 :
    m7bbco_00bba_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_5 :
    m7bbco_00bba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_6 :
    m7bbco_00bba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_7 :
    m7bbco_00bba_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_8 :
    m7bbco_00bba_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_9 :
    m7bbco_00bba_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_10 :
    m7bbco_00bba_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_11 :
    m7bbco_00bba_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_12 :
    m7bbco_00bba_odBoxOk 12
      ⟨32, 33, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_13 :
    m7bbco_00bba_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_14 :
    m7bbco_00bba_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_15 :
    m7bbco_00bba_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_16 :
    m7bbco_00bba_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_17 :
    m7bbco_00bba_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_18 :
    m7bbco_00bba_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_19 :
    m7bbco_00bba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_20 :
    m7bbco_00bba_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_21 :
    m7bbco_00bba_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_22 :
    m7bbco_00bba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_23 :
    m7bbco_00bba_odBoxOk 12
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_24 :
    m7bbco_00bba_odBoxOk 12
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_25 :
    m7bbco_00bba_odBoxOk 12
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_26 :
    m7bbco_00bba_odBoxOk 12
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_27 :
    m7bbco_00bba_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_28 :
    m7bbco_00bba_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_29 :
    m7bbco_00bba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_30 :
    m7bbco_00bba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_31 :
    m7bbco_00bba_odBoxOk 12
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_32 :
    m7bbco_00bba_odBoxOk 12
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_33 :
    m7bbco_00bba_odBoxOk 12
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_34 :
    m7bbco_00bba_odBoxOk 12
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_35 :
    m7bbco_00bba_odBoxOk 12
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_36 :
    m7bbco_00bba_odBoxOk 12
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_37 :
    m7bbco_00bba_odBoxOk 12
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_38 :
    m7bbco_00bba_odBoxOk 12
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_39 :
    m7bbco_00bba_odBoxOk 12
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od12_40 :
    m7bbco_00bba_odBoxOk 12
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_00bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 12
      48 1 13 1 m7bbco_00bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od12_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbco_00bba_od13_0 :
    m7bbco_00bba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_1 :
    m7bbco_00bba_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_2 :
    m7bbco_00bba_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_3 :
    m7bbco_00bba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_4 :
    m7bbco_00bba_odBoxOk 13
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_5 :
    m7bbco_00bba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_6 :
    m7bbco_00bba_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_7 :
    m7bbco_00bba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_8 :
    m7bbco_00bba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_9 :
    m7bbco_00bba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_10 :
    m7bbco_00bba_odBoxOk 13
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_11 :
    m7bbco_00bba_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_12 :
    m7bbco_00bba_odBoxOk 13
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_13 :
    m7bbco_00bba_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_14 :
    m7bbco_00bba_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_15 :
    m7bbco_00bba_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_16 :
    m7bbco_00bba_odBoxOk 13
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_17 :
    m7bbco_00bba_odBoxOk 13
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_18 :
    m7bbco_00bba_odBoxOk 13
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_19 :
    m7bbco_00bba_odBoxOk 13
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_20 :
    m7bbco_00bba_odBoxOk 13
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_21 :
    m7bbco_00bba_odBoxOk 13
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_22 :
    m7bbco_00bba_odBoxOk 13
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_23 :
    m7bbco_00bba_odBoxOk 13
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_24 :
    m7bbco_00bba_odBoxOk 13
      ⟨27, 29, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_25 :
    m7bbco_00bba_odBoxOk 13
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_26 :
    m7bbco_00bba_odBoxOk 13
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_27 :
    m7bbco_00bba_odBoxOk 13
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_28 :
    m7bbco_00bba_odBoxOk 13
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_29 :
    m7bbco_00bba_odBoxOk 13
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_30 :
    m7bbco_00bba_odBoxOk 13
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_31 :
    m7bbco_00bba_odBoxOk 13
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_32 :
    m7bbco_00bba_odBoxOk 13
      ⟨43, 47, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od13_33 :
    m7bbco_00bba_odBoxOk 13
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_00bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 13
      48 1 14 1 m7bbco_00bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od13_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbco_00bba_od14_0 :
    m7bbco_00bba_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_1 :
    m7bbco_00bba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_2 :
    m7bbco_00bba_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_3 :
    m7bbco_00bba_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_4 :
    m7bbco_00bba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_5 :
    m7bbco_00bba_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_6 :
    m7bbco_00bba_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_7 :
    m7bbco_00bba_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_8 :
    m7bbco_00bba_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_9 :
    m7bbco_00bba_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_10 :
    m7bbco_00bba_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_11 :
    m7bbco_00bba_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_12 :
    m7bbco_00bba_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_13 :
    m7bbco_00bba_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_14 :
    m7bbco_00bba_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_15 :
    m7bbco_00bba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_16 :
    m7bbco_00bba_odBoxOk 14
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_17 :
    m7bbco_00bba_odBoxOk 14
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_18 :
    m7bbco_00bba_odBoxOk 14
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_19 :
    m7bbco_00bba_odBoxOk 14
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_20 :
    m7bbco_00bba_odBoxOk 14
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_21 :
    m7bbco_00bba_odBoxOk 14
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_22 :
    m7bbco_00bba_odBoxOk 14
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_23 :
    m7bbco_00bba_odBoxOk 14
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_24 :
    m7bbco_00bba_odBoxOk 14
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_25 :
    m7bbco_00bba_odBoxOk 14
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_26 :
    m7bbco_00bba_odBoxOk 14
      ⟨63, 67, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_27 :
    m7bbco_00bba_odBoxOk 14
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_28 :
    m7bbco_00bba_odBoxOk 14
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_29 :
    m7bbco_00bba_odBoxOk 14
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_30 :
    m7bbco_00bba_odBoxOk 14
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_31 :
    m7bbco_00bba_odBoxOk 14
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_32 :
    m7bbco_00bba_odBoxOk 14
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od14_33 :
    m7bbco_00bba_odBoxOk 14
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_00bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 14
      48 1 15 1 m7bbco_00bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od14_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbco_00bba_od15_0 :
    m7bbco_00bba_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_1 :
    m7bbco_00bba_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_2 :
    m7bbco_00bba_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_3 :
    m7bbco_00bba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_4 :
    m7bbco_00bba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_5 :
    m7bbco_00bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_6 :
    m7bbco_00bba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_7 :
    m7bbco_00bba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_8 :
    m7bbco_00bba_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_9 :
    m7bbco_00bba_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_10 :
    m7bbco_00bba_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_11 :
    m7bbco_00bba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_12 :
    m7bbco_00bba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_13 :
    m7bbco_00bba_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_14 :
    m7bbco_00bba_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_15 :
    m7bbco_00bba_odBoxOk 15
      ⟨43, 45, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_16 :
    m7bbco_00bba_odBoxOk 15
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_17 :
    m7bbco_00bba_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_18 :
    m7bbco_00bba_odBoxOk 15
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_19 :
    m7bbco_00bba_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_20 :
    m7bbco_00bba_odBoxOk 15
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_21 :
    m7bbco_00bba_odBoxOk 15
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_22 :
    m7bbco_00bba_odBoxOk 15
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_23 :
    m7bbco_00bba_odBoxOk 15
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_24 :
    m7bbco_00bba_odBoxOk 15
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_25 :
    m7bbco_00bba_odBoxOk 15
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_26 :
    m7bbco_00bba_odBoxOk 15
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_27 :
    m7bbco_00bba_odBoxOk 15
      ⟨77, 81, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_28 :
    m7bbco_00bba_odBoxOk 15
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_29 :
    m7bbco_00bba_odBoxOk 15
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od15_30 :
    m7bbco_00bba_odBoxOk 15
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_00bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 15
      48 1 16 1 m7bbco_00bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od15_30 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
