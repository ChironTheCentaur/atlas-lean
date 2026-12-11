/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 12 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..16]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od13_0 :
    m9a4r_00_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_1 :
    m9a4r_00_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_2 :
    m9a4r_00_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_3 :
    m9a4r_00_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_4 :
    m9a4r_00_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_5 :
    m9a4r_00_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_6 :
    m9a4r_00_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_7 :
    m9a4r_00_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_8 :
    m9a4r_00_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_9 :
    m9a4r_00_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_10 :
    m9a4r_00_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_11 :
    m9a4r_00_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_12 :
    m9a4r_00_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_13 :
    m9a4r_00_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_14 :
    m9a4r_00_odBoxOk 13
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_15 :
    m9a4r_00_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_16 :
    m9a4r_00_odBoxOk 13
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_17 :
    m9a4r_00_odBoxOk 13
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_18 :
    m9a4r_00_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_19 :
    m9a4r_00_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_20 :
    m9a4r_00_odBoxOk 13
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_21 :
    m9a4r_00_odBoxOk 13
      ⟨21, 22, 1, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_22 :
    m9a4r_00_odBoxOk 13
      ⟨22, 23, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_23 :
    m9a4r_00_odBoxOk 13
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_24 :
    m9a4r_00_odBoxOk 13
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_25 :
    m9a4r_00_odBoxOk 13
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_26 :
    m9a4r_00_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_27 :
    m9a4r_00_odBoxOk 13
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_28 :
    m9a4r_00_odBoxOk 13
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_29 :
    m9a4r_00_odBoxOk 13
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_30 :
    m9a4r_00_odBoxOk 13
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_31 :
    m9a4r_00_odBoxOk 13
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_32 :
    m9a4r_00_odBoxOk 13
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_33 :
    m9a4r_00_odBoxOk 13
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_34 :
    m9a4r_00_odBoxOk 13
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_35 :
    m9a4r_00_odBoxOk 13
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_36 :
    m9a4r_00_odBoxOk 13
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_37 :
    m9a4r_00_odBoxOk 13
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od13_38 :
    m9a4r_00_odBoxOk 13
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 13
      48 1 14 1 m9a4r_00_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od13_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od14_0 :
    m9a4r_00_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_1 :
    m9a4r_00_odBoxOk 14
      ⟨121, 123, 8, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_2 :
    m9a4r_00_odBoxOk 14
      ⟨123, 125, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_3 :
    m9a4r_00_odBoxOk 14
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_4 :
    m9a4r_00_odBoxOk 14
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_5 :
    m9a4r_00_odBoxOk 14
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_6 :
    m9a4r_00_odBoxOk 14
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_7 :
    m9a4r_00_odBoxOk 14
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_8 :
    m9a4r_00_odBoxOk 14
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_9 :
    m9a4r_00_odBoxOk 14
      ⟨137, 141, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_10 :
    m9a4r_00_odBoxOk 14
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_11 :
    m9a4r_00_odBoxOk 14
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_12 :
    m9a4r_00_odBoxOk 14
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_13 :
    m9a4r_00_odBoxOk 14
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_14 :
    m9a4r_00_odBoxOk 14
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_15 :
    m9a4r_00_odBoxOk 14
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_16 :
    m9a4r_00_odBoxOk 14
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_17 :
    m9a4r_00_odBoxOk 14
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_18 :
    m9a4r_00_odBoxOk 14
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_19 :
    m9a4r_00_odBoxOk 14
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_20 :
    m9a4r_00_odBoxOk 14
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_21 :
    m9a4r_00_odBoxOk 14
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_22 :
    m9a4r_00_odBoxOk 14
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_23 :
    m9a4r_00_odBoxOk 14
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_24 :
    m9a4r_00_odBoxOk 14
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_25 :
    m9a4r_00_odBoxOk 14
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_26 :
    m9a4r_00_odBoxOk 14
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_27 :
    m9a4r_00_odBoxOk 14
      ⟨209, 217, 8, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_28 :
    m9a4r_00_odBoxOk 14
      ⟨217, 225, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_29 :
    m9a4r_00_odBoxOk 14
      ⟨225, 233, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_30 :
    m9a4r_00_odBoxOk 14
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_31 :
    m9a4r_00_odBoxOk 14
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_32 :
    m9a4r_00_odBoxOk 14
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_33 :
    m9a4r_00_odBoxOk 14
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_34 :
    m9a4r_00_odBoxOk 14
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_35 :
    m9a4r_00_odBoxOk 14
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_36 :
    m9a4r_00_odBoxOk 14
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_37 :
    m9a4r_00_odBoxOk 14
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_38 :
    m9a4r_00_odBoxOk 14
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_39 :
    m9a4r_00_odBoxOk 14
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_40 :
    m9a4r_00_odBoxOk 14
      ⟨313, 321, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_41 :
    m9a4r_00_odBoxOk 14
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_42 :
    m9a4r_00_odBoxOk 14
      ⟨329, 345, 8, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_43 :
    m9a4r_00_odBoxOk 14
      ⟨345, 361, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_44 :
    m9a4r_00_odBoxOk 14
      ⟨722, 745, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od14_45 :
    m9a4r_00_odBoxOk 14
      ⟨745, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 14
      48 1 15 1 m9a4r_00_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od14_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od15_0 :
    m9a4r_00_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_1 :
    m9a4r_00_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_2 :
    m9a4r_00_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_3 :
    m9a4r_00_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_4 :
    m9a4r_00_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_5 :
    m9a4r_00_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_6 :
    m9a4r_00_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_7 :
    m9a4r_00_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_8 :
    m9a4r_00_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_9 :
    m9a4r_00_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_10 :
    m9a4r_00_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_11 :
    m9a4r_00_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_12 :
    m9a4r_00_odBoxOk 15
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_13 :
    m9a4r_00_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_14 :
    m9a4r_00_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_15 :
    m9a4r_00_odBoxOk 15
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_16 :
    m9a4r_00_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_17 :
    m9a4r_00_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_18 :
    m9a4r_00_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_19 :
    m9a4r_00_odBoxOk 15
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_20 :
    m9a4r_00_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_21 :
    m9a4r_00_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_22 :
    m9a4r_00_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_23 :
    m9a4r_00_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_24 :
    m9a4r_00_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_25 :
    m9a4r_00_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_26 :
    m9a4r_00_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_27 :
    m9a4r_00_odBoxOk 15
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_28 :
    m9a4r_00_odBoxOk 15
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_29 :
    m9a4r_00_odBoxOk 15
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_30 :
    m9a4r_00_odBoxOk 15
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_31 :
    m9a4r_00_odBoxOk 15
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_32 :
    m9a4r_00_odBoxOk 15
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_33 :
    m9a4r_00_odBoxOk 15
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od15_34 :
    m9a4r_00_odBoxOk 15
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 15
      48 1 16 1 m9a4r_00_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od15_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a4r_00_od16_0 :
    m9a4r_00_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_1 :
    m9a4r_00_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_2 :
    m9a4r_00_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_3 :
    m9a4r_00_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_4 :
    m9a4r_00_odBoxOk 16
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_5 :
    m9a4r_00_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_6 :
    m9a4r_00_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_7 :
    m9a4r_00_odBoxOk 16
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_8 :
    m9a4r_00_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_9 :
    m9a4r_00_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_10 :
    m9a4r_00_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_11 :
    m9a4r_00_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_12 :
    m9a4r_00_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_13 :
    m9a4r_00_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_14 :
    m9a4r_00_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_15 :
    m9a4r_00_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_16 :
    m9a4r_00_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_17 :
    m9a4r_00_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_18 :
    m9a4r_00_odBoxOk 16
      ⟨99, 103, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_19 :
    m9a4r_00_odBoxOk 16
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_20 :
    m9a4r_00_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_21 :
    m9a4r_00_odBoxOk 16
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_22 :
    m9a4r_00_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_23 :
    m9a4r_00_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_24 :
    m9a4r_00_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_25 :
    m9a4r_00_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_26 :
    m9a4r_00_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_27 :
    m9a4r_00_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_28 :
    m9a4r_00_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_29 :
    m9a4r_00_odBoxOk 16
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_30 :
    m9a4r_00_odBoxOk 16
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_31 :
    m9a4r_00_odBoxOk 16
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_32 :
    m9a4r_00_odBoxOk 16
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_33 :
    m9a4r_00_odBoxOk 16
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_34 :
    m9a4r_00_odBoxOk 16
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_35 :
    m9a4r_00_odBoxOk 16
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_36 :
    m9a4r_00_odBoxOk 16
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od16_37 :
    m9a4r_00_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9a4r_00_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 16
      48 1 17 1 m9a4r_00_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od16_37 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
