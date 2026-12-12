/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..20]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od13_0 :
    m9t07s_03bba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_1 :
    m9t07s_03bba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_2 :
    m9t07s_03bba_odBoxOk 13
      ⟨116, 117, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_3 :
    m9t07s_03bba_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_4 :
    m9t07s_03bba_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_5 :
    m9t07s_03bba_odBoxOk 13
      ⟨121, 123, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_6 :
    m9t07s_03bba_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_7 :
    m9t07s_03bba_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_8 :
    m9t07s_03bba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_9 :
    m9t07s_03bba_odBoxOk 13
      ⟨129, 133, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_10 :
    m9t07s_03bba_odBoxOk 13
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_11 :
    m9t07s_03bba_odBoxOk 13
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_12 :
    m9t07s_03bba_odBoxOk 13
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_13 :
    m9t07s_03bba_odBoxOk 13
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_14 :
    m9t07s_03bba_odBoxOk 13
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_15 :
    m9t07s_03bba_odBoxOk 13
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_16 :
    m9t07s_03bba_odBoxOk 13
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_17 :
    m9t07s_03bba_odBoxOk 13
      ⟨161, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_18 :
    m9t07s_03bba_odBoxOk 13
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_19 :
    m9t07s_03bba_odBoxOk 13
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_20 :
    m9t07s_03bba_odBoxOk 13
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_21 :
    m9t07s_03bba_odBoxOk 13
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_22 :
    m9t07s_03bba_odBoxOk 13
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_23 :
    m9t07s_03bba_odBoxOk 13
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_24 :
    m9t07s_03bba_odBoxOk 13
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_25 :
    m9t07s_03bba_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_26 :
    m9t07s_03bba_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_27 :
    m9t07s_03bba_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_28 :
    m9t07s_03bba_odBoxOk 13
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_29 :
    m9t07s_03bba_odBoxOk 13
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_30 :
    m9t07s_03bba_odBoxOk 13
      ⟨265, 281, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_31 :
    m9t07s_03bba_odBoxOk 13
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_32 :
    m9t07s_03bba_odBoxOk 13
      ⟨297, 313, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_33 :
    m9t07s_03bba_odBoxOk 13
      ⟨313, 329, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_34 :
    m9t07s_03bba_odBoxOk 13
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_35 :
    m9t07s_03bba_odBoxOk 13
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od13_36 :
    m9t07s_03bba_odBoxOk 13
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 13
      48 1 14 1 m9t07s_03bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od13_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od14_0 :
    m9t07s_03bba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_1 :
    m9t07s_03bba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_2 :
    m9t07s_03bba_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_3 :
    m9t07s_03bba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_4 :
    m9t07s_03bba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_5 :
    m9t07s_03bba_odBoxOk 14
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_6 :
    m9t07s_03bba_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_7 :
    m9t07s_03bba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_8 :
    m9t07s_03bba_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_9 :
    m9t07s_03bba_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_10 :
    m9t07s_03bba_odBoxOk 14
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_11 :
    m9t07s_03bba_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_12 :
    m9t07s_03bba_odBoxOk 14
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_13 :
    m9t07s_03bba_odBoxOk 14
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_14 :
    m9t07s_03bba_odBoxOk 14
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_15 :
    m9t07s_03bba_odBoxOk 14
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_16 :
    m9t07s_03bba_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_17 :
    m9t07s_03bba_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_18 :
    m9t07s_03bba_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_19 :
    m9t07s_03bba_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_20 :
    m9t07s_03bba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_21 :
    m9t07s_03bba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_22 :
    m9t07s_03bba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_23 :
    m9t07s_03bba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_24 :
    m9t07s_03bba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_25 :
    m9t07s_03bba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_26 :
    m9t07s_03bba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_27 :
    m9t07s_03bba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_28 :
    m9t07s_03bba_odBoxOk 14
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_29 :
    m9t07s_03bba_odBoxOk 14
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_30 :
    m9t07s_03bba_odBoxOk 14
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_31 :
    m9t07s_03bba_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_32 :
    m9t07s_03bba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_33 :
    m9t07s_03bba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_34 :
    m9t07s_03bba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_35 :
    m9t07s_03bba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_36 :
    m9t07s_03bba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_37 :
    m9t07s_03bba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_38 :
    m9t07s_03bba_odBoxOk 14
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_39 :
    m9t07s_03bba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_40 :
    m9t07s_03bba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_41 :
    m9t07s_03bba_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_42 :
    m9t07s_03bba_odBoxOk 14
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_43 :
    m9t07s_03bba_odBoxOk 14
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_44 :
    m9t07s_03bba_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_45 :
    m9t07s_03bba_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od14_46 :
    m9t07s_03bba_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 14
      48 1 15 1 m9t07s_03bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od14_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od15_0 :
    m9t07s_03bba_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_1 :
    m9t07s_03bba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_2 :
    m9t07s_03bba_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_3 :
    m9t07s_03bba_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_4 :
    m9t07s_03bba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_5 :
    m9t07s_03bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_6 :
    m9t07s_03bba_odBoxOk 15
      ⟨35, 36, 2, 31, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_7 :
    m9t07s_03bba_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_8 :
    m9t07s_03bba_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_9 :
    m9t07s_03bba_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_10 :
    m9t07s_03bba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_11 :
    m9t07s_03bba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_12 :
    m9t07s_03bba_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_13 :
    m9t07s_03bba_odBoxOk 15
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_14 :
    m9t07s_03bba_odBoxOk 15
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_15 :
    m9t07s_03bba_odBoxOk 15
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_16 :
    m9t07s_03bba_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_17 :
    m9t07s_03bba_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_18 :
    m9t07s_03bba_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_19 :
    m9t07s_03bba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_20 :
    m9t07s_03bba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_21 :
    m9t07s_03bba_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_22 :
    m9t07s_03bba_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_23 :
    m9t07s_03bba_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_24 :
    m9t07s_03bba_odBoxOk 15
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_25 :
    m9t07s_03bba_odBoxOk 15
      ⟨33, 35, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_26 :
    m9t07s_03bba_odBoxOk 15
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_27 :
    m9t07s_03bba_odBoxOk 15
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_28 :
    m9t07s_03bba_odBoxOk 15
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_29 :
    m9t07s_03bba_odBoxOk 15
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_30 :
    m9t07s_03bba_odBoxOk 15
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od15_31 :
    m9t07s_03bba_odBoxOk 15
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 15
      48 1 16 1 m9t07s_03bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od15_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od16_0 :
    m9t07s_03bba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_1 :
    m9t07s_03bba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_2 :
    m9t07s_03bba_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_3 :
    m9t07s_03bba_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_4 :
    m9t07s_03bba_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_5 :
    m9t07s_03bba_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_6 :
    m9t07s_03bba_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_7 :
    m9t07s_03bba_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_8 :
    m9t07s_03bba_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_9 :
    m9t07s_03bba_odBoxOk 16
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_10 :
    m9t07s_03bba_odBoxOk 16
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_11 :
    m9t07s_03bba_odBoxOk 16
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_12 :
    m9t07s_03bba_odBoxOk 16
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_13 :
    m9t07s_03bba_odBoxOk 16
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_14 :
    m9t07s_03bba_odBoxOk 16
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_15 :
    m9t07s_03bba_odBoxOk 16
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_16 :
    m9t07s_03bba_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_17 :
    m9t07s_03bba_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_18 :
    m9t07s_03bba_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_19 :
    m9t07s_03bba_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_20 :
    m9t07s_03bba_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_21 :
    m9t07s_03bba_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_22 :
    m9t07s_03bba_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_23 :
    m9t07s_03bba_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_24 :
    m9t07s_03bba_odBoxOk 16
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_25 :
    m9t07s_03bba_odBoxOk 16
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_26 :
    m9t07s_03bba_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_27 :
    m9t07s_03bba_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_28 :
    m9t07s_03bba_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_29 :
    m9t07s_03bba_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_30 :
    m9t07s_03bba_odBoxOk 16
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_31 :
    m9t07s_03bba_odBoxOk 16
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_32 :
    m9t07s_03bba_odBoxOk 16
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_33 :
    m9t07s_03bba_odBoxOk 16
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_34 :
    m9t07s_03bba_odBoxOk 16
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_35 :
    m9t07s_03bba_odBoxOk 16
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_36 :
    m9t07s_03bba_odBoxOk 16
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_37 :
    m9t07s_03bba_odBoxOk 16
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_38 :
    m9t07s_03bba_odBoxOk 16
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_39 :
    m9t07s_03bba_odBoxOk 16
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_40 :
    m9t07s_03bba_odBoxOk 16
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od16_41 :
    m9t07s_03bba_odBoxOk 16
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 16
      48 1 17 1 m9t07s_03bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od16_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od17_0 :
    m9t07s_03bba_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_1 :
    m9t07s_03bba_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_2 :
    m9t07s_03bba_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_3 :
    m9t07s_03bba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_4 :
    m9t07s_03bba_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_5 :
    m9t07s_03bba_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_6 :
    m9t07s_03bba_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_7 :
    m9t07s_03bba_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_8 :
    m9t07s_03bba_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_9 :
    m9t07s_03bba_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_10 :
    m9t07s_03bba_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_11 :
    m9t07s_03bba_odBoxOk 17
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_12 :
    m9t07s_03bba_odBoxOk 17
      ⟨93, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_13 :
    m9t07s_03bba_odBoxOk 17
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_14 :
    m9t07s_03bba_odBoxOk 17
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_15 :
    m9t07s_03bba_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_16 :
    m9t07s_03bba_odBoxOk 17
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_17 :
    m9t07s_03bba_odBoxOk 17
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_18 :
    m9t07s_03bba_odBoxOk 17
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_19 :
    m9t07s_03bba_odBoxOk 17
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_20 :
    m9t07s_03bba_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_21 :
    m9t07s_03bba_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_22 :
    m9t07s_03bba_odBoxOk 17
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_23 :
    m9t07s_03bba_odBoxOk 17
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_24 :
    m9t07s_03bba_odBoxOk 17
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_25 :
    m9t07s_03bba_odBoxOk 17
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_26 :
    m9t07s_03bba_odBoxOk 17
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_27 :
    m9t07s_03bba_odBoxOk 17
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od17_28 :
    m9t07s_03bba_odBoxOk 17
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 17
      48 1 18 1 m9t07s_03bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od17_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od18_0 :
    m9t07s_03bba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_1 :
    m9t07s_03bba_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_2 :
    m9t07s_03bba_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_3 :
    m9t07s_03bba_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_4 :
    m9t07s_03bba_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_5 :
    m9t07s_03bba_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_6 :
    m9t07s_03bba_odBoxOk 18
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_7 :
    m9t07s_03bba_odBoxOk 18
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_8 :
    m9t07s_03bba_odBoxOk 18
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_9 :
    m9t07s_03bba_odBoxOk 18
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_10 :
    m9t07s_03bba_odBoxOk 18
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_11 :
    m9t07s_03bba_odBoxOk 18
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_12 :
    m9t07s_03bba_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_13 :
    m9t07s_03bba_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_14 :
    m9t07s_03bba_odBoxOk 18
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_15 :
    m9t07s_03bba_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_16 :
    m9t07s_03bba_odBoxOk 18
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_17 :
    m9t07s_03bba_odBoxOk 18
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_18 :
    m9t07s_03bba_odBoxOk 18
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_19 :
    m9t07s_03bba_odBoxOk 18
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_20 :
    m9t07s_03bba_odBoxOk 18
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_21 :
    m9t07s_03bba_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_22 :
    m9t07s_03bba_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_23 :
    m9t07s_03bba_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_24 :
    m9t07s_03bba_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_25 :
    m9t07s_03bba_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_26 :
    m9t07s_03bba_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_27 :
    m9t07s_03bba_odBoxOk 18
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_28 :
    m9t07s_03bba_odBoxOk 18
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_29 :
    m9t07s_03bba_odBoxOk 18
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_30 :
    m9t07s_03bba_odBoxOk 18
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_31 :
    m9t07s_03bba_odBoxOk 18
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_32 :
    m9t07s_03bba_odBoxOk 18
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_33 :
    m9t07s_03bba_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_34 :
    m9t07s_03bba_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od18_35 :
    m9t07s_03bba_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 18
      48 1 19 1 m9t07s_03bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od18_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od19_0 :
    m9t07s_03bba_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_1 :
    m9t07s_03bba_odBoxOk 19
      ⟨81, 83, 4, 28, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_2 :
    m9t07s_03bba_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_3 :
    m9t07s_03bba_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_4 :
    m9t07s_03bba_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_5 :
    m9t07s_03bba_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_6 :
    m9t07s_03bba_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_7 :
    m9t07s_03bba_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_8 :
    m9t07s_03bba_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_9 :
    m9t07s_03bba_odBoxOk 19
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_10 :
    m9t07s_03bba_odBoxOk 19
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_11 :
    m9t07s_03bba_odBoxOk 19
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_12 :
    m9t07s_03bba_odBoxOk 19
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_13 :
    m9t07s_03bba_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_14 :
    m9t07s_03bba_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_15 :
    m9t07s_03bba_odBoxOk 19
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_16 :
    m9t07s_03bba_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_17 :
    m9t07s_03bba_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_18 :
    m9t07s_03bba_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_19 :
    m9t07s_03bba_odBoxOk 19
      ⟨34, 36, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_20 :
    m9t07s_03bba_odBoxOk 19
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_21 :
    m9t07s_03bba_odBoxOk 19
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_22 :
    m9t07s_03bba_odBoxOk 19
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_23 :
    m9t07s_03bba_odBoxOk 19
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_24 :
    m9t07s_03bba_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od19_25 :
    m9t07s_03bba_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 19
      48 1 20 1 m9t07s_03bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od19_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07s_03bba_od20_0 :
    m9t07s_03bba_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_1 :
    m9t07s_03bba_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_2 :
    m9t07s_03bba_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_3 :
    m9t07s_03bba_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_4 :
    m9t07s_03bba_odBoxOk 20
      ⟨44, 45, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_5 :
    m9t07s_03bba_odBoxOk 20
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_6 :
    m9t07s_03bba_odBoxOk 20
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_7 :
    m9t07s_03bba_odBoxOk 20
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_8 :
    m9t07s_03bba_odBoxOk 20
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_9 :
    m9t07s_03bba_odBoxOk 20
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_10 :
    m9t07s_03bba_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_11 :
    m9t07s_03bba_odBoxOk 20
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_12 :
    m9t07s_03bba_odBoxOk 20
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_13 :
    m9t07s_03bba_odBoxOk 20
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_14 :
    m9t07s_03bba_odBoxOk 20
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_15 :
    m9t07s_03bba_odBoxOk 20
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_16 :
    m9t07s_03bba_odBoxOk 20
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_17 :
    m9t07s_03bba_odBoxOk 20
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_18 :
    m9t07s_03bba_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_19 :
    m9t07s_03bba_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_20 :
    m9t07s_03bba_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_21 :
    m9t07s_03bba_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_22 :
    m9t07s_03bba_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_23 :
    m9t07s_03bba_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_24 :
    m9t07s_03bba_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_25 :
    m9t07s_03bba_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_26 :
    m9t07s_03bba_odBoxOk 20
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_27 :
    m9t07s_03bba_odBoxOk 20
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_28 :
    m9t07s_03bba_odBoxOk 20
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_29 :
    m9t07s_03bba_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_30 :
    m9t07s_03bba_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od20_31 :
    m9t07s_03bba_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 20
      48 1 21 1 m9t07s_03bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od20_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
