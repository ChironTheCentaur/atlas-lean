/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 11 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..19]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od13_0 :
    b6sh_07bbbba_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_1 :
    b6sh_07bbbba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_2 :
    b6sh_07bbbba_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_3 :
    b6sh_07bbbba_odBoxOk 13
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_4 :
    b6sh_07bbbba_odBoxOk 13
      ⟨119, 121, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_5 :
    b6sh_07bbbba_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_6 :
    b6sh_07bbbba_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_7 :
    b6sh_07bbbba_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_8 :
    b6sh_07bbbba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_9 :
    b6sh_07bbbba_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_10 :
    b6sh_07bbbba_odBoxOk 13
      ⟨131, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_11 :
    b6sh_07bbbba_odBoxOk 13
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_12 :
    b6sh_07bbbba_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_13 :
    b6sh_07bbbba_odBoxOk 13
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_14 :
    b6sh_07bbbba_odBoxOk 13
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_15 :
    b6sh_07bbbba_odBoxOk 13
      ⟨151, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_16 :
    b6sh_07bbbba_odBoxOk 13
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_17 :
    b6sh_07bbbba_odBoxOk 13
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_18 :
    b6sh_07bbbba_odBoxOk 13
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_19 :
    b6sh_07bbbba_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_20 :
    b6sh_07bbbba_odBoxOk 13
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_21 :
    b6sh_07bbbba_odBoxOk 13
      ⟨175, 183, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_22 :
    b6sh_07bbbba_odBoxOk 13
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_23 :
    b6sh_07bbbba_odBoxOk 13
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_24 :
    b6sh_07bbbba_odBoxOk 13
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_25 :
    b6sh_07bbbba_odBoxOk 13
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_26 :
    b6sh_07bbbba_odBoxOk 13
      ⟨215, 223, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_27 :
    b6sh_07bbbba_odBoxOk 13
      ⟨223, 231, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_28 :
    b6sh_07bbbba_odBoxOk 13
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_29 :
    b6sh_07bbbba_odBoxOk 13
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_30 :
    b6sh_07bbbba_odBoxOk 13
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_31 :
    b6sh_07bbbba_odBoxOk 13
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_32 :
    b6sh_07bbbba_odBoxOk 13
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_33 :
    b6sh_07bbbba_odBoxOk 13
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_34 :
    b6sh_07bbbba_odBoxOk 13
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_35 :
    b6sh_07bbbba_odBoxOk 13
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_36 :
    b6sh_07bbbba_odBoxOk 13
      ⟨295, 303, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_37 :
    b6sh_07bbbba_odBoxOk 13
      ⟨303, 319, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_38 :
    b6sh_07bbbba_odBoxOk 13
      ⟨319, 335, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_39 :
    b6sh_07bbbba_odBoxOk 13
      ⟨335, 351, 8, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_40 :
    b6sh_07bbbba_odBoxOk 13
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od13_41 :
    b6sh_07bbbba_odBoxOk 13
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 13
      48 1 14 1 b6sh_07bbbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od13_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od14_0 :
    b6sh_07bbbba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_1 :
    b6sh_07bbbba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_2 :
    b6sh_07bbbba_odBoxOk 14
      ⟨62, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_3 :
    b6sh_07bbbba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_4 :
    b6sh_07bbbba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_5 :
    b6sh_07bbbba_odBoxOk 14
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_6 :
    b6sh_07bbbba_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_7 :
    b6sh_07bbbba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_8 :
    b6sh_07bbbba_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_9 :
    b6sh_07bbbba_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_10 :
    b6sh_07bbbba_odBoxOk 14
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_11 :
    b6sh_07bbbba_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_12 :
    b6sh_07bbbba_odBoxOk 14
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_13 :
    b6sh_07bbbba_odBoxOk 14
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_14 :
    b6sh_07bbbba_odBoxOk 14
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_15 :
    b6sh_07bbbba_odBoxOk 14
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_16 :
    b6sh_07bbbba_odBoxOk 14
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_17 :
    b6sh_07bbbba_odBoxOk 14
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_18 :
    b6sh_07bbbba_odBoxOk 14
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_19 :
    b6sh_07bbbba_odBoxOk 14
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_20 :
    b6sh_07bbbba_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_21 :
    b6sh_07bbbba_odBoxOk 14
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_22 :
    b6sh_07bbbba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_23 :
    b6sh_07bbbba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_24 :
    b6sh_07bbbba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_25 :
    b6sh_07bbbba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_26 :
    b6sh_07bbbba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_27 :
    b6sh_07bbbba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_28 :
    b6sh_07bbbba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_29 :
    b6sh_07bbbba_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_30 :
    b6sh_07bbbba_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_31 :
    b6sh_07bbbba_odBoxOk 14
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_32 :
    b6sh_07bbbba_odBoxOk 14
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_33 :
    b6sh_07bbbba_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_34 :
    b6sh_07bbbba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_35 :
    b6sh_07bbbba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_36 :
    b6sh_07bbbba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_37 :
    b6sh_07bbbba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_38 :
    b6sh_07bbbba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_39 :
    b6sh_07bbbba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_40 :
    b6sh_07bbbba_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_41 :
    b6sh_07bbbba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_42 :
    b6sh_07bbbba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_43 :
    b6sh_07bbbba_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_44 :
    b6sh_07bbbba_odBoxOk 14
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_45 :
    b6sh_07bbbba_odBoxOk 14
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_46 :
    b6sh_07bbbba_odBoxOk 14
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_47 :
    b6sh_07bbbba_odBoxOk 14
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od14_48 :
    b6sh_07bbbba_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 14
      48 1 15 1 b6sh_07bbbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od14_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od15_0 :
    b6sh_07bbbba_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_1 :
    b6sh_07bbbba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_2 :
    b6sh_07bbbba_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_3 :
    b6sh_07bbbba_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_4 :
    b6sh_07bbbba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_5 :
    b6sh_07bbbba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_6 :
    b6sh_07bbbba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_7 :
    b6sh_07bbbba_odBoxOk 15
      ⟨71, 73, 4, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_8 :
    b6sh_07bbbba_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_9 :
    b6sh_07bbbba_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_10 :
    b6sh_07bbbba_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_11 :
    b6sh_07bbbba_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_12 :
    b6sh_07bbbba_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_13 :
    b6sh_07bbbba_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_14 :
    b6sh_07bbbba_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_15 :
    b6sh_07bbbba_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_16 :
    b6sh_07bbbba_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_17 :
    b6sh_07bbbba_odBoxOk 15
      ⟨91, 95, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_18 :
    b6sh_07bbbba_odBoxOk 15
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_19 :
    b6sh_07bbbba_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_20 :
    b6sh_07bbbba_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_21 :
    b6sh_07bbbba_odBoxOk 15
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_22 :
    b6sh_07bbbba_odBoxOk 15
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_23 :
    b6sh_07bbbba_odBoxOk 15
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_24 :
    b6sh_07bbbba_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_25 :
    b6sh_07bbbba_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_26 :
    b6sh_07bbbba_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_27 :
    b6sh_07bbbba_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_28 :
    b6sh_07bbbba_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_29 :
    b6sh_07bbbba_odBoxOk 15
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_30 :
    b6sh_07bbbba_odBoxOk 15
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_31 :
    b6sh_07bbbba_odBoxOk 15
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_32 :
    b6sh_07bbbba_odBoxOk 15
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_33 :
    b6sh_07bbbba_odBoxOk 15
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_34 :
    b6sh_07bbbba_odBoxOk 15
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_35 :
    b6sh_07bbbba_odBoxOk 15
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_36 :
    b6sh_07bbbba_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od15_37 :
    b6sh_07bbbba_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 15
      48 1 16 1 b6sh_07bbbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od16_0 :
    b6sh_07bbbba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_1 :
    b6sh_07bbbba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_2 :
    b6sh_07bbbba_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_3 :
    b6sh_07bbbba_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_4 :
    b6sh_07bbbba_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_5 :
    b6sh_07bbbba_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_6 :
    b6sh_07bbbba_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_7 :
    b6sh_07bbbba_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_8 :
    b6sh_07bbbba_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_9 :
    b6sh_07bbbba_odBoxOk 16
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_10 :
    b6sh_07bbbba_odBoxOk 16
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_11 :
    b6sh_07bbbba_odBoxOk 16
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_12 :
    b6sh_07bbbba_odBoxOk 16
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_13 :
    b6sh_07bbbba_odBoxOk 16
      ⟨81, 82, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_14 :
    b6sh_07bbbba_odBoxOk 16
      ⟨41, 42, 2, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_15 :
    b6sh_07bbbba_odBoxOk 16
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_16 :
    b6sh_07bbbba_odBoxOk 16
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_17 :
    b6sh_07bbbba_odBoxOk 16
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_18 :
    b6sh_07bbbba_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_19 :
    b6sh_07bbbba_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_20 :
    b6sh_07bbbba_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_21 :
    b6sh_07bbbba_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_22 :
    b6sh_07bbbba_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_23 :
    b6sh_07bbbba_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_24 :
    b6sh_07bbbba_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_25 :
    b6sh_07bbbba_odBoxOk 16
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_26 :
    b6sh_07bbbba_odBoxOk 16
      ⟨53, 55, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_27 :
    b6sh_07bbbba_odBoxOk 16
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_28 :
    b6sh_07bbbba_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_29 :
    b6sh_07bbbba_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_30 :
    b6sh_07bbbba_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_31 :
    b6sh_07bbbba_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_32 :
    b6sh_07bbbba_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_33 :
    b6sh_07bbbba_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_34 :
    b6sh_07bbbba_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_35 :
    b6sh_07bbbba_odBoxOk 16
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_36 :
    b6sh_07bbbba_odBoxOk 16
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_37 :
    b6sh_07bbbba_odBoxOk 16
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_38 :
    b6sh_07bbbba_odBoxOk 16
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_39 :
    b6sh_07bbbba_odBoxOk 16
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_40 :
    b6sh_07bbbba_odBoxOk 16
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_41 :
    b6sh_07bbbba_odBoxOk 16
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_42 :
    b6sh_07bbbba_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od16_43 :
    b6sh_07bbbba_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 16
      48 1 17 1 b6sh_07bbbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od16_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od17_0 :
    b6sh_07bbbba_odBoxOk 17
      ⟨72, 73, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_1 :
    b6sh_07bbbba_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_2 :
    b6sh_07bbbba_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_3 :
    b6sh_07bbbba_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_4 :
    b6sh_07bbbba_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_5 :
    b6sh_07bbbba_odBoxOk 17
      ⟨77, 79, 4, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_6 :
    b6sh_07bbbba_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_7 :
    b6sh_07bbbba_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_8 :
    b6sh_07bbbba_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_9 :
    b6sh_07bbbba_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_10 :
    b6sh_07bbbba_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_11 :
    b6sh_07bbbba_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_12 :
    b6sh_07bbbba_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_13 :
    b6sh_07bbbba_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_14 :
    b6sh_07bbbba_odBoxOk 17
      ⟨95, 99, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_15 :
    b6sh_07bbbba_odBoxOk 17
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_16 :
    b6sh_07bbbba_odBoxOk 17
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_17 :
    b6sh_07bbbba_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_18 :
    b6sh_07bbbba_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_19 :
    b6sh_07bbbba_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_20 :
    b6sh_07bbbba_odBoxOk 17
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_21 :
    b6sh_07bbbba_odBoxOk 17
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_22 :
    b6sh_07bbbba_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_23 :
    b6sh_07bbbba_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_24 :
    b6sh_07bbbba_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_25 :
    b6sh_07bbbba_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_26 :
    b6sh_07bbbba_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_27 :
    b6sh_07bbbba_odBoxOk 17
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_28 :
    b6sh_07bbbba_odBoxOk 17
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_29 :
    b6sh_07bbbba_odBoxOk 17
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_30 :
    b6sh_07bbbba_odBoxOk 17
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_31 :
    b6sh_07bbbba_odBoxOk 17
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_32 :
    b6sh_07bbbba_odBoxOk 17
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od17_33 :
    b6sh_07bbbba_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 17
      48 1 18 1 b6sh_07bbbba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od17_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od18_0 :
    b6sh_07bbbba_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_1 :
    b6sh_07bbbba_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_2 :
    b6sh_07bbbba_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_3 :
    b6sh_07bbbba_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_4 :
    b6sh_07bbbba_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_5 :
    b6sh_07bbbba_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_6 :
    b6sh_07bbbba_odBoxOk 18
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_7 :
    b6sh_07bbbba_odBoxOk 18
      ⟨83, 84, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_8 :
    b6sh_07bbbba_odBoxOk 18
      ⟨84, 85, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_9 :
    b6sh_07bbbba_odBoxOk 18
      ⟨85, 86, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_10 :
    b6sh_07bbbba_odBoxOk 18
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_11 :
    b6sh_07bbbba_odBoxOk 18
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_12 :
    b6sh_07bbbba_odBoxOk 18
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_13 :
    b6sh_07bbbba_odBoxOk 18
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_14 :
    b6sh_07bbbba_odBoxOk 18
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_15 :
    b6sh_07bbbba_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_16 :
    b6sh_07bbbba_odBoxOk 18
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_17 :
    b6sh_07bbbba_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_18 :
    b6sh_07bbbba_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_19 :
    b6sh_07bbbba_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_20 :
    b6sh_07bbbba_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_21 :
    b6sh_07bbbba_odBoxOk 18
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_22 :
    b6sh_07bbbba_odBoxOk 18
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_23 :
    b6sh_07bbbba_odBoxOk 18
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_24 :
    b6sh_07bbbba_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_25 :
    b6sh_07bbbba_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_26 :
    b6sh_07bbbba_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_27 :
    b6sh_07bbbba_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_28 :
    b6sh_07bbbba_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_29 :
    b6sh_07bbbba_odBoxOk 18
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_30 :
    b6sh_07bbbba_odBoxOk 18
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_31 :
    b6sh_07bbbba_odBoxOk 18
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_32 :
    b6sh_07bbbba_odBoxOk 18
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_33 :
    b6sh_07bbbba_odBoxOk 18
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_34 :
    b6sh_07bbbba_odBoxOk 18
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_35 :
    b6sh_07bbbba_odBoxOk 18
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_36 :
    b6sh_07bbbba_odBoxOk 18
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_37 :
    b6sh_07bbbba_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od18_38 :
    b6sh_07bbbba_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 18
      48 1 19 1 b6sh_07bbbba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od18_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6sh_07bbbba_od19_0 :
    b6sh_07bbbba_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_1 :
    b6sh_07bbbba_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_2 :
    b6sh_07bbbba_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_3 :
    b6sh_07bbbba_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_4 :
    b6sh_07bbbba_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_5 :
    b6sh_07bbbba_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_6 :
    b6sh_07bbbba_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_7 :
    b6sh_07bbbba_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_8 :
    b6sh_07bbbba_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_9 :
    b6sh_07bbbba_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_10 :
    b6sh_07bbbba_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_11 :
    b6sh_07bbbba_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_12 :
    b6sh_07bbbba_odBoxOk 19
      ⟨25, 26, 1, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_13 :
    b6sh_07bbbba_odBoxOk 19
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_14 :
    b6sh_07bbbba_odBoxOk 19
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_15 :
    b6sh_07bbbba_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_16 :
    b6sh_07bbbba_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_17 :
    b6sh_07bbbba_odBoxOk 19
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_18 :
    b6sh_07bbbba_odBoxOk 19
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_19 :
    b6sh_07bbbba_odBoxOk 19
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_20 :
    b6sh_07bbbba_odBoxOk 19
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_21 :
    b6sh_07bbbba_odBoxOk 19
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_22 :
    b6sh_07bbbba_odBoxOk 19
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_23 :
    b6sh_07bbbba_odBoxOk 19
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_24 :
    b6sh_07bbbba_odBoxOk 19
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_25 :
    b6sh_07bbbba_odBoxOk 19
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_26 :
    b6sh_07bbbba_odBoxOk 19
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_27 :
    b6sh_07bbbba_odBoxOk 19
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_28 :
    b6sh_07bbbba_odBoxOk 19
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_29 :
    b6sh_07bbbba_odBoxOk 19
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_30 :
    b6sh_07bbbba_odBoxOk 19
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od19_31 :
    b6sh_07bbbba_odBoxOk 19
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 19
      48 1 20 1 b6sh_07bbbba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od19_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
