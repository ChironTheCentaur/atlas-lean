/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bbaCore

/-!
# Mixed Odd Chunk 12 for `[0.51275,0.5135]x[1.3325,1.33375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..16]` for `m7ba_08bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08bba_od13_0 :
    m7ba_08bba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_1 :
    m7ba_08bba_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_2 :
    m7ba_08bba_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_3 :
    m7ba_08bba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_4 :
    m7ba_08bba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_5 :
    m7ba_08bba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_6 :
    m7ba_08bba_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_7 :
    m7ba_08bba_odBoxOk 13
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_8 :
    m7ba_08bba_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_9 :
    m7ba_08bba_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_10 :
    m7ba_08bba_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_11 :
    m7ba_08bba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_12 :
    m7ba_08bba_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_13 :
    m7ba_08bba_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_14 :
    m7ba_08bba_odBoxOk 13
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_15 :
    m7ba_08bba_odBoxOk 13
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_16 :
    m7ba_08bba_odBoxOk 13
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_17 :
    m7ba_08bba_odBoxOk 13
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_18 :
    m7ba_08bba_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_19 :
    m7ba_08bba_odBoxOk 13
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_20 :
    m7ba_08bba_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_21 :
    m7ba_08bba_odBoxOk 13
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_22 :
    m7ba_08bba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_23 :
    m7ba_08bba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_24 :
    m7ba_08bba_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_25 :
    m7ba_08bba_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_26 :
    m7ba_08bba_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_27 :
    m7ba_08bba_odBoxOk 13
      ⟨93, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_28 :
    m7ba_08bba_odBoxOk 13
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_29 :
    m7ba_08bba_odBoxOk 13
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_30 :
    m7ba_08bba_odBoxOk 13
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_31 :
    m7ba_08bba_odBoxOk 13
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_32 :
    m7ba_08bba_odBoxOk 13
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_33 :
    m7ba_08bba_odBoxOk 13
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_34 :
    m7ba_08bba_odBoxOk 13
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_35 :
    m7ba_08bba_odBoxOk 13
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_36 :
    m7ba_08bba_odBoxOk 13
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_37 :
    m7ba_08bba_odBoxOk 13
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_38 :
    m7ba_08bba_odBoxOk 13
      ⟨137, 145, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_39 :
    m7ba_08bba_odBoxOk 13
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_40 :
    m7ba_08bba_odBoxOk 13
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_41 :
    m7ba_08bba_odBoxOk 13
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_42 :
    m7ba_08bba_odBoxOk 13
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_43 :
    m7ba_08bba_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od13_44 :
    m7ba_08bba_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bba_pPos m7ba_08bba_pNeg m7ba_08bba_pPosCol m7ba_08bba_pNegCol
      2051 2054 5330 5335 4000 13
      48 1 14 1 m7ba_08bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od13_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bba_od14_0 :
    m7ba_08bba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_1 :
    m7ba_08bba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_2 :
    m7ba_08bba_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_3 :
    m7ba_08bba_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_4 :
    m7ba_08bba_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_5 :
    m7ba_08bba_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_6 :
    m7ba_08bba_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_7 :
    m7ba_08bba_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_8 :
    m7ba_08bba_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_9 :
    m7ba_08bba_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_10 :
    m7ba_08bba_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_11 :
    m7ba_08bba_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_12 :
    m7ba_08bba_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_13 :
    m7ba_08bba_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_14 :
    m7ba_08bba_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_15 :
    m7ba_08bba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_16 :
    m7ba_08bba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_17 :
    m7ba_08bba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_18 :
    m7ba_08bba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_19 :
    m7ba_08bba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_20 :
    m7ba_08bba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_21 :
    m7ba_08bba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_22 :
    m7ba_08bba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_23 :
    m7ba_08bba_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_24 :
    m7ba_08bba_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_25 :
    m7ba_08bba_odBoxOk 14
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_26 :
    m7ba_08bba_odBoxOk 14
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_27 :
    m7ba_08bba_odBoxOk 14
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_28 :
    m7ba_08bba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_29 :
    m7ba_08bba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_30 :
    m7ba_08bba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_31 :
    m7ba_08bba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_32 :
    m7ba_08bba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_33 :
    m7ba_08bba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_34 :
    m7ba_08bba_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_35 :
    m7ba_08bba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_36 :
    m7ba_08bba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_37 :
    m7ba_08bba_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_38 :
    m7ba_08bba_odBoxOk 14
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_39 :
    m7ba_08bba_odBoxOk 14
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_40 :
    m7ba_08bba_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_41 :
    m7ba_08bba_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od14_42 :
    m7ba_08bba_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bba_pPos m7ba_08bba_pNeg m7ba_08bba_pPosCol m7ba_08bba_pNegCol
      2051 2054 5330 5335 4000 14
      48 1 15 1 m7ba_08bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od14_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bba_od15_0 :
    m7ba_08bba_odBoxOk 15
      ⟨64, 65, 4, 32, 13, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_1 :
    m7ba_08bba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_2 :
    m7ba_08bba_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_3 :
    m7ba_08bba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_4 :
    m7ba_08bba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_5 :
    m7ba_08bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_6 :
    m7ba_08bba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_7 :
    m7ba_08bba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_8 :
    m7ba_08bba_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_9 :
    m7ba_08bba_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_10 :
    m7ba_08bba_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_11 :
    m7ba_08bba_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_12 :
    m7ba_08bba_odBoxOk 15
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_13 :
    m7ba_08bba_odBoxOk 15
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_14 :
    m7ba_08bba_odBoxOk 15
      ⟨78, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_15 :
    m7ba_08bba_odBoxOk 15
      ⟨79, 80, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_16 :
    m7ba_08bba_odBoxOk 15
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_17 :
    m7ba_08bba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_18 :
    m7ba_08bba_odBoxOk 15
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_19 :
    m7ba_08bba_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_20 :
    m7ba_08bba_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_21 :
    m7ba_08bba_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_22 :
    m7ba_08bba_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_23 :
    m7ba_08bba_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_24 :
    m7ba_08bba_odBoxOk 15
      ⟨24, 25, 1, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_25 :
    m7ba_08bba_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_26 :
    m7ba_08bba_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_27 :
    m7ba_08bba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_28 :
    m7ba_08bba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_29 :
    m7ba_08bba_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_30 :
    m7ba_08bba_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_31 :
    m7ba_08bba_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_32 :
    m7ba_08bba_odBoxOk 15
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_33 :
    m7ba_08bba_odBoxOk 15
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_34 :
    m7ba_08bba_odBoxOk 15
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_35 :
    m7ba_08bba_odBoxOk 15
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_36 :
    m7ba_08bba_odBoxOk 15
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_37 :
    m7ba_08bba_odBoxOk 15
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_38 :
    m7ba_08bba_odBoxOk 15
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_39 :
    m7ba_08bba_odBoxOk 15
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_40 :
    m7ba_08bba_odBoxOk 15
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od15_41 :
    m7ba_08bba_odBoxOk 15
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bba_pPos m7ba_08bba_pNeg m7ba_08bba_pPosCol m7ba_08bba_pNegCol
      2051 2054 5330 5335 4000 15
      48 1 16 1 m7ba_08bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od15_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08bba_od16_0 :
    m7ba_08bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_1 :
    m7ba_08bba_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_2 :
    m7ba_08bba_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_3 :
    m7ba_08bba_odBoxOk 16
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_4 :
    m7ba_08bba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_5 :
    m7ba_08bba_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_6 :
    m7ba_08bba_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_7 :
    m7ba_08bba_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_8 :
    m7ba_08bba_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_9 :
    m7ba_08bba_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_10 :
    m7ba_08bba_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_11 :
    m7ba_08bba_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_12 :
    m7ba_08bba_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_13 :
    m7ba_08bba_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_14 :
    m7ba_08bba_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_15 :
    m7ba_08bba_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_16 :
    m7ba_08bba_odBoxOk 16
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_17 :
    m7ba_08bba_odBoxOk 16
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_18 :
    m7ba_08bba_odBoxOk 16
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_19 :
    m7ba_08bba_odBoxOk 16
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_20 :
    m7ba_08bba_odBoxOk 16
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_21 :
    m7ba_08bba_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_22 :
    m7ba_08bba_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_23 :
    m7ba_08bba_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_24 :
    m7ba_08bba_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_25 :
    m7ba_08bba_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_26 :
    m7ba_08bba_odBoxOk 16
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_27 :
    m7ba_08bba_odBoxOk 16
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_28 :
    m7ba_08bba_odBoxOk 16
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_29 :
    m7ba_08bba_odBoxOk 16
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_30 :
    m7ba_08bba_odBoxOk 16
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_31 :
    m7ba_08bba_odBoxOk 16
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_32 :
    m7ba_08bba_odBoxOk 16
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_33 :
    m7ba_08bba_odBoxOk 16
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_34 :
    m7ba_08bba_odBoxOk 16
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od16_35 :
    m7ba_08bba_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bba_pPos m7ba_08bba_pNeg m7ba_08bba_pPosCol m7ba_08bba_pNegCol
      2051 2054 5330 5335 4000 16
      48 1 17 1 m7ba_08bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od16_35 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
