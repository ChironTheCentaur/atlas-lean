/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04aCore

/-!
# Mixed Odd Chunk 11 for `[0.51425,0.514625]x[1.374375,1.375781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `m7hbbr_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04a_od12_0 :
    m7hbbr_04a_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_1 :
    m7hbbr_04a_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_2 :
    m7hbbr_04a_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_3 :
    m7hbbr_04a_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_4 :
    m7hbbr_04a_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_5 :
    m7hbbr_04a_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_6 :
    m7hbbr_04a_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_7 :
    m7hbbr_04a_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_8 :
    m7hbbr_04a_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_9 :
    m7hbbr_04a_odBoxOk 12
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_10 :
    m7hbbr_04a_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_11 :
    m7hbbr_04a_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_12 :
    m7hbbr_04a_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_13 :
    m7hbbr_04a_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_14 :
    m7hbbr_04a_odBoxOk 12
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_15 :
    m7hbbr_04a_odBoxOk 12
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_16 :
    m7hbbr_04a_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_17 :
    m7hbbr_04a_odBoxOk 12
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_18 :
    m7hbbr_04a_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_19 :
    m7hbbr_04a_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_20 :
    m7hbbr_04a_odBoxOk 12
      ⟨38, 39, 2, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_21 :
    m7hbbr_04a_odBoxOk 12
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_22 :
    m7hbbr_04a_odBoxOk 12
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_23 :
    m7hbbr_04a_odBoxOk 12
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_24 :
    m7hbbr_04a_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_25 :
    m7hbbr_04a_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_26 :
    m7hbbr_04a_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_27 :
    m7hbbr_04a_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_28 :
    m7hbbr_04a_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_29 :
    m7hbbr_04a_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_30 :
    m7hbbr_04a_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_31 :
    m7hbbr_04a_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_32 :
    m7hbbr_04a_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_33 :
    m7hbbr_04a_odBoxOk 12
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_34 :
    m7hbbr_04a_odBoxOk 12
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_35 :
    m7hbbr_04a_odBoxOk 12
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_36 :
    m7hbbr_04a_odBoxOk 12
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_37 :
    m7hbbr_04a_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_38 :
    m7hbbr_04a_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_39 :
    m7hbbr_04a_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_40 :
    m7hbbr_04a_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_41 :
    m7hbbr_04a_odBoxOk 12
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_42 :
    m7hbbr_04a_odBoxOk 12
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_43 :
    m7hbbr_04a_odBoxOk 12
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_44 :
    m7hbbr_04a_odBoxOk 12
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_45 :
    m7hbbr_04a_odBoxOk 12
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_46 :
    m7hbbr_04a_odBoxOk 12
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_47 :
    m7hbbr_04a_odBoxOk 12
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_48 :
    m7hbbr_04a_odBoxOk 12
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_49 :
    m7hbbr_04a_odBoxOk 12
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_50 :
    m7hbbr_04a_odBoxOk 12
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od12_51 :
    m7hbbr_04a_odBoxOk 12
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_04a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04a_pPos m7hbbr_04a_pNeg m7hbbr_04a_pPosCol m7hbbr_04a_pNegCol
      16456 16468 43980 44025 32000 12
      48 1 13 1 m7hbbr_04a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od12_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_04a_od13_0 :
    m7hbbr_04a_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_1 :
    m7hbbr_04a_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_2 :
    m7hbbr_04a_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_3 :
    m7hbbr_04a_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_4 :
    m7hbbr_04a_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_5 :
    m7hbbr_04a_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_6 :
    m7hbbr_04a_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_7 :
    m7hbbr_04a_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_8 :
    m7hbbr_04a_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_9 :
    m7hbbr_04a_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_10 :
    m7hbbr_04a_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_11 :
    m7hbbr_04a_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_12 :
    m7hbbr_04a_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_13 :
    m7hbbr_04a_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_14 :
    m7hbbr_04a_odBoxOk 13
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_15 :
    m7hbbr_04a_odBoxOk 13
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_16 :
    m7hbbr_04a_odBoxOk 13
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_17 :
    m7hbbr_04a_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_18 :
    m7hbbr_04a_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_19 :
    m7hbbr_04a_odBoxOk 13
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_20 :
    m7hbbr_04a_odBoxOk 13
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_21 :
    m7hbbr_04a_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_22 :
    m7hbbr_04a_odBoxOk 13
      ⟨43, 45, 2, 27, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_23 :
    m7hbbr_04a_odBoxOk 13
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_24 :
    m7hbbr_04a_odBoxOk 13
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_25 :
    m7hbbr_04a_odBoxOk 13
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_26 :
    m7hbbr_04a_odBoxOk 13
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_27 :
    m7hbbr_04a_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_28 :
    m7hbbr_04a_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_29 :
    m7hbbr_04a_odBoxOk 13
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_30 :
    m7hbbr_04a_odBoxOk 13
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_31 :
    m7hbbr_04a_odBoxOk 13
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_32 :
    m7hbbr_04a_odBoxOk 13
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_33 :
    m7hbbr_04a_odBoxOk 13
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_34 :
    m7hbbr_04a_odBoxOk 13
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_35 :
    m7hbbr_04a_odBoxOk 13
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_36 :
    m7hbbr_04a_odBoxOk 13
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_37 :
    m7hbbr_04a_odBoxOk 13
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od13_38 :
    m7hbbr_04a_odBoxOk 13
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_04a_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04a_pPos m7hbbr_04a_pNeg m7hbbr_04a_pPosCol m7hbbr_04a_pNegCol
      16456 16468 43980 44025 32000 13
      48 1 14 1 m7hbbr_04a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od13_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hbbr_04a_od14_0 :
    m7hbbr_04a_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_1 :
    m7hbbr_04a_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_2 :
    m7hbbr_04a_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_3 :
    m7hbbr_04a_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_4 :
    m7hbbr_04a_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_5 :
    m7hbbr_04a_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_6 :
    m7hbbr_04a_odBoxOk 14
      ⟨66, 67, 4, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_7 :
    m7hbbr_04a_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_8 :
    m7hbbr_04a_odBoxOk 14
      ⟨34, 35, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_9 :
    m7hbbr_04a_odBoxOk 14
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_10 :
    m7hbbr_04a_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_11 :
    m7hbbr_04a_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_12 :
    m7hbbr_04a_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_13 :
    m7hbbr_04a_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_14 :
    m7hbbr_04a_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_15 :
    m7hbbr_04a_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_16 :
    m7hbbr_04a_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_17 :
    m7hbbr_04a_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_18 :
    m7hbbr_04a_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_19 :
    m7hbbr_04a_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_20 :
    m7hbbr_04a_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_21 :
    m7hbbr_04a_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_22 :
    m7hbbr_04a_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_23 :
    m7hbbr_04a_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_24 :
    m7hbbr_04a_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_25 :
    m7hbbr_04a_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_26 :
    m7hbbr_04a_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_27 :
    m7hbbr_04a_odBoxOk 14
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_28 :
    m7hbbr_04a_odBoxOk 14
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_29 :
    m7hbbr_04a_odBoxOk 14
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_30 :
    m7hbbr_04a_odBoxOk 14
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_31 :
    m7hbbr_04a_odBoxOk 14
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_32 :
    m7hbbr_04a_odBoxOk 14
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_33 :
    m7hbbr_04a_odBoxOk 14
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_34 :
    m7hbbr_04a_odBoxOk 14
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_35 :
    m7hbbr_04a_odBoxOk 14
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_36 :
    m7hbbr_04a_odBoxOk 14
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_37 :
    m7hbbr_04a_odBoxOk 14
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_38 :
    m7hbbr_04a_odBoxOk 14
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_39 :
    m7hbbr_04a_odBoxOk 14
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_40 :
    m7hbbr_04a_odBoxOk 14
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_41 :
    m7hbbr_04a_odBoxOk 14
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_42 :
    m7hbbr_04a_odBoxOk 14
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_43 :
    m7hbbr_04a_odBoxOk 14
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_44 :
    m7hbbr_04a_odBoxOk 14
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04a_od14_45 :
    m7hbbr_04a_odBoxOk 14
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7hbbr_04a_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04a_pPos m7hbbr_04a_pNeg m7hbbr_04a_pPosCol m7hbbr_04a_pNegCol
      16456 16468 43980 44025 32000 14
      48 1 15 1 m7hbbr_04a_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04a_od14_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
