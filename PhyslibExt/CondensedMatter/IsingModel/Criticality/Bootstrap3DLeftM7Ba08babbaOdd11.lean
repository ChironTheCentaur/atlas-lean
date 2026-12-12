/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaCore

/-!
# Mixed Odd Chunk 11 for `[0.512375,0.51275]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `m7ba_08babba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babba_od12_0 :
    m7ba_08babba_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_1 :
    m7ba_08babba_odBoxOk 12
      ⟨105, 107, 8, 35, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_2 :
    m7ba_08babba_odBoxOk 12
      ⟨107, 109, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_3 :
    m7ba_08babba_odBoxOk 12
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_4 :
    m7ba_08babba_odBoxOk 12
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_5 :
    m7ba_08babba_odBoxOk 12
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_6 :
    m7ba_08babba_odBoxOk 12
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_7 :
    m7ba_08babba_odBoxOk 12
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_8 :
    m7ba_08babba_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_9 :
    m7ba_08babba_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_10 :
    m7ba_08babba_odBoxOk 12
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_11 :
    m7ba_08babba_odBoxOk 12
      ⟨125, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_12 :
    m7ba_08babba_odBoxOk 12
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_13 :
    m7ba_08babba_odBoxOk 12
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_14 :
    m7ba_08babba_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_15 :
    m7ba_08babba_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_16 :
    m7ba_08babba_odBoxOk 12
      ⟨135, 139, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_17 :
    m7ba_08babba_odBoxOk 12
      ⟨139, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_18 :
    m7ba_08babba_odBoxOk 12
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_19 :
    m7ba_08babba_odBoxOk 12
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_20 :
    m7ba_08babba_odBoxOk 12
      ⟨151, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_21 :
    m7ba_08babba_odBoxOk 12
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_22 :
    m7ba_08babba_odBoxOk 12
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_23 :
    m7ba_08babba_odBoxOk 12
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_24 :
    m7ba_08babba_odBoxOk 12
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_25 :
    m7ba_08babba_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_26 :
    m7ba_08babba_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_27 :
    m7ba_08babba_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_28 :
    m7ba_08babba_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_29 :
    m7ba_08babba_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_30 :
    m7ba_08babba_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_31 :
    m7ba_08babba_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_32 :
    m7ba_08babba_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_33 :
    m7ba_08babba_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_34 :
    m7ba_08babba_odBoxOk 12
      ⟨207, 215, 8, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_35 :
    m7ba_08babba_odBoxOk 12
      ⟨215, 223, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_36 :
    m7ba_08babba_odBoxOk 12
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_37 :
    m7ba_08babba_odBoxOk 12
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_38 :
    m7ba_08babba_odBoxOk 12
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_39 :
    m7ba_08babba_odBoxOk 12
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_40 :
    m7ba_08babba_odBoxOk 12
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_41 :
    m7ba_08babba_odBoxOk 12
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_42 :
    m7ba_08babba_odBoxOk 12
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_43 :
    m7ba_08babba_odBoxOk 12
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_44 :
    m7ba_08babba_odBoxOk 12
      ⟨287, 295, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_45 :
    m7ba_08babba_odBoxOk 12
      ⟨295, 303, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_46 :
    m7ba_08babba_odBoxOk 12
      ⟨303, 319, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_47 :
    m7ba_08babba_odBoxOk 12
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_48 :
    m7ba_08babba_odBoxOk 12
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_49 :
    m7ba_08babba_odBoxOk 12
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od12_50 :
    m7ba_08babba_odBoxOk 12
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 12
      48 1 13 1 m7ba_08babba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od12_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od13_0 :
    m7ba_08babba_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_1 :
    m7ba_08babba_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_2 :
    m7ba_08babba_odBoxOk 13
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_3 :
    m7ba_08babba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_4 :
    m7ba_08babba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_5 :
    m7ba_08babba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_6 :
    m7ba_08babba_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_7 :
    m7ba_08babba_odBoxOk 13
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_8 :
    m7ba_08babba_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_9 :
    m7ba_08babba_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_10 :
    m7ba_08babba_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_11 :
    m7ba_08babba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_12 :
    m7ba_08babba_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_13 :
    m7ba_08babba_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_14 :
    m7ba_08babba_odBoxOk 13
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_15 :
    m7ba_08babba_odBoxOk 13
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_16 :
    m7ba_08babba_odBoxOk 13
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_17 :
    m7ba_08babba_odBoxOk 13
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_18 :
    m7ba_08babba_odBoxOk 13
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_19 :
    m7ba_08babba_odBoxOk 13
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_20 :
    m7ba_08babba_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_21 :
    m7ba_08babba_odBoxOk 13
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_22 :
    m7ba_08babba_odBoxOk 13
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_23 :
    m7ba_08babba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_24 :
    m7ba_08babba_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_25 :
    m7ba_08babba_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_26 :
    m7ba_08babba_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_27 :
    m7ba_08babba_odBoxOk 13
      ⟨93, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_28 :
    m7ba_08babba_odBoxOk 13
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_29 :
    m7ba_08babba_odBoxOk 13
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_30 :
    m7ba_08babba_odBoxOk 13
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_31 :
    m7ba_08babba_odBoxOk 13
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_32 :
    m7ba_08babba_odBoxOk 13
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_33 :
    m7ba_08babba_odBoxOk 13
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_34 :
    m7ba_08babba_odBoxOk 13
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_35 :
    m7ba_08babba_odBoxOk 13
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_36 :
    m7ba_08babba_odBoxOk 13
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_37 :
    m7ba_08babba_odBoxOk 13
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_38 :
    m7ba_08babba_odBoxOk 13
      ⟨137, 145, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_39 :
    m7ba_08babba_odBoxOk 13
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_40 :
    m7ba_08babba_odBoxOk 13
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_41 :
    m7ba_08babba_odBoxOk 13
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_42 :
    m7ba_08babba_odBoxOk 13
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_43 :
    m7ba_08babba_odBoxOk 13
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od13_44 :
    m7ba_08babba_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 13
      48 1 14 1 m7ba_08babba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od13_44 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od14_0 :
    m7ba_08babba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_1 :
    m7ba_08babba_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_2 :
    m7ba_08babba_odBoxOk 14
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_3 :
    m7ba_08babba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_4 :
    m7ba_08babba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_5 :
    m7ba_08babba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_6 :
    m7ba_08babba_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_7 :
    m7ba_08babba_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_8 :
    m7ba_08babba_odBoxOk 14
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_9 :
    m7ba_08babba_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_10 :
    m7ba_08babba_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_11 :
    m7ba_08babba_odBoxOk 14
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_12 :
    m7ba_08babba_odBoxOk 14
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_13 :
    m7ba_08babba_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_14 :
    m7ba_08babba_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_15 :
    m7ba_08babba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_16 :
    m7ba_08babba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_17 :
    m7ba_08babba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_18 :
    m7ba_08babba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_19 :
    m7ba_08babba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_20 :
    m7ba_08babba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_21 :
    m7ba_08babba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_22 :
    m7ba_08babba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_23 :
    m7ba_08babba_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_24 :
    m7ba_08babba_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_25 :
    m7ba_08babba_odBoxOk 14
      ⟨26, 27, 1, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_26 :
    m7ba_08babba_odBoxOk 14
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_27 :
    m7ba_08babba_odBoxOk 14
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_28 :
    m7ba_08babba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_29 :
    m7ba_08babba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_30 :
    m7ba_08babba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_31 :
    m7ba_08babba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_32 :
    m7ba_08babba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_33 :
    m7ba_08babba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_34 :
    m7ba_08babba_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_35 :
    m7ba_08babba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_36 :
    m7ba_08babba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_37 :
    m7ba_08babba_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_38 :
    m7ba_08babba_odBoxOk 14
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_39 :
    m7ba_08babba_odBoxOk 14
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_40 :
    m7ba_08babba_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_41 :
    m7ba_08babba_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od14_42 :
    m7ba_08babba_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08babba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 14
      48 1 15 1 m7ba_08babba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od14_42 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
