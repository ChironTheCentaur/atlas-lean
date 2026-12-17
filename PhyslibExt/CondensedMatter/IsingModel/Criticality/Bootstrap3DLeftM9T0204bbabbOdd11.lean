/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabbCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.386125,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..22]` for `m9t02_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbabb_od13_0 :
    m9t02_04bbabb_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_1 :
    m9t02_04bbabb_odBoxOk 13
      ⟨57, 58, 4, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_2 :
    m9t02_04bbabb_odBoxOk 13
      ⟨116, 117, 8, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_3 :
    m9t02_04bbabb_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_4 :
    m9t02_04bbabb_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_5 :
    m9t02_04bbabb_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_6 :
    m9t02_04bbabb_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_7 :
    m9t02_04bbabb_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_8 :
    m9t02_04bbabb_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_9 :
    m9t02_04bbabb_odBoxOk 13
      ⟨129, 131, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_10 :
    m9t02_04bbabb_odBoxOk 13
      ⟨131, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_11 :
    m9t02_04bbabb_odBoxOk 13
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_12 :
    m9t02_04bbabb_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_13 :
    m9t02_04bbabb_odBoxOk 13
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_14 :
    m9t02_04bbabb_odBoxOk 13
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_15 :
    m9t02_04bbabb_odBoxOk 13
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_16 :
    m9t02_04bbabb_odBoxOk 13
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_17 :
    m9t02_04bbabb_odBoxOk 13
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_18 :
    m9t02_04bbabb_odBoxOk 13
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_19 :
    m9t02_04bbabb_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_20 :
    m9t02_04bbabb_odBoxOk 13
      ⟨171, 175, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_21 :
    m9t02_04bbabb_odBoxOk 13
      ⟨175, 183, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_22 :
    m9t02_04bbabb_odBoxOk 13
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_23 :
    m9t02_04bbabb_odBoxOk 13
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_24 :
    m9t02_04bbabb_odBoxOk 13
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_25 :
    m9t02_04bbabb_odBoxOk 13
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_26 :
    m9t02_04bbabb_odBoxOk 13
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_27 :
    m9t02_04bbabb_odBoxOk 13
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_28 :
    m9t02_04bbabb_odBoxOk 13
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_29 :
    m9t02_04bbabb_odBoxOk 13
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_30 :
    m9t02_04bbabb_odBoxOk 13
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_31 :
    m9t02_04bbabb_odBoxOk 13
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_32 :
    m9t02_04bbabb_odBoxOk 13
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_33 :
    m9t02_04bbabb_odBoxOk 13
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_34 :
    m9t02_04bbabb_odBoxOk 13
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_35 :
    m9t02_04bbabb_odBoxOk 13
      ⟨287, 303, 8, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_36 :
    m9t02_04bbabb_odBoxOk 13
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_37 :
    m9t02_04bbabb_odBoxOk 13
      ⟨319, 335, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_38 :
    m9t02_04bbabb_odBoxOk 13
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_39 :
    m9t02_04bbabb_odBoxOk 13
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od13_40 :
    m9t02_04bbabb_odBoxOk 13
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 13
      48 1 14 1 m9t02_04bbabb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od13_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od14_0 :
    m9t02_04bbabb_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_1 :
    m9t02_04bbabb_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_2 :
    m9t02_04bbabb_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_3 :
    m9t02_04bbabb_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_4 :
    m9t02_04bbabb_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_5 :
    m9t02_04bbabb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_6 :
    m9t02_04bbabb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_7 :
    m9t02_04bbabb_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_8 :
    m9t02_04bbabb_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_9 :
    m9t02_04bbabb_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_10 :
    m9t02_04bbabb_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_11 :
    m9t02_04bbabb_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_12 :
    m9t02_04bbabb_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_13 :
    m9t02_04bbabb_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_14 :
    m9t02_04bbabb_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_15 :
    m9t02_04bbabb_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_16 :
    m9t02_04bbabb_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_17 :
    m9t02_04bbabb_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_18 :
    m9t02_04bbabb_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_19 :
    m9t02_04bbabb_odBoxOk 14
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_20 :
    m9t02_04bbabb_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_21 :
    m9t02_04bbabb_odBoxOk 14
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_22 :
    m9t02_04bbabb_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_23 :
    m9t02_04bbabb_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_24 :
    m9t02_04bbabb_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_25 :
    m9t02_04bbabb_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_26 :
    m9t02_04bbabb_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_27 :
    m9t02_04bbabb_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_28 :
    m9t02_04bbabb_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_29 :
    m9t02_04bbabb_odBoxOk 14
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_30 :
    m9t02_04bbabb_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_31 :
    m9t02_04bbabb_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_32 :
    m9t02_04bbabb_odBoxOk 14
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_33 :
    m9t02_04bbabb_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_34 :
    m9t02_04bbabb_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_35 :
    m9t02_04bbabb_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_36 :
    m9t02_04bbabb_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od14_37 :
    m9t02_04bbabb_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 14
      48 1 15 1 m9t02_04bbabb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od14_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od15_0 :
    m9t02_04bbabb_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_1 :
    m9t02_04bbabb_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_2 :
    m9t02_04bbabb_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_3 :
    m9t02_04bbabb_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_4 :
    m9t02_04bbabb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_5 :
    m9t02_04bbabb_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_6 :
    m9t02_04bbabb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_7 :
    m9t02_04bbabb_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_8 :
    m9t02_04bbabb_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_9 :
    m9t02_04bbabb_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_10 :
    m9t02_04bbabb_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_11 :
    m9t02_04bbabb_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_12 :
    m9t02_04bbabb_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_13 :
    m9t02_04bbabb_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_14 :
    m9t02_04bbabb_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_15 :
    m9t02_04bbabb_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_16 :
    m9t02_04bbabb_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_17 :
    m9t02_04bbabb_odBoxOk 15
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_18 :
    m9t02_04bbabb_odBoxOk 15
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_19 :
    m9t02_04bbabb_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_20 :
    m9t02_04bbabb_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_21 :
    m9t02_04bbabb_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_22 :
    m9t02_04bbabb_odBoxOk 15
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_23 :
    m9t02_04bbabb_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_24 :
    m9t02_04bbabb_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_25 :
    m9t02_04bbabb_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_26 :
    m9t02_04bbabb_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_27 :
    m9t02_04bbabb_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_28 :
    m9t02_04bbabb_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_29 :
    m9t02_04bbabb_odBoxOk 15
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_30 :
    m9t02_04bbabb_odBoxOk 15
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_31 :
    m9t02_04bbabb_odBoxOk 15
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_32 :
    m9t02_04bbabb_odBoxOk 15
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_33 :
    m9t02_04bbabb_odBoxOk 15
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_34 :
    m9t02_04bbabb_odBoxOk 15
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_35 :
    m9t02_04bbabb_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od15_36 :
    m9t02_04bbabb_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 15
      48 1 16 1 m9t02_04bbabb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od16_0 :
    m9t02_04bbabb_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_1 :
    m9t02_04bbabb_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_2 :
    m9t02_04bbabb_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_3 :
    m9t02_04bbabb_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_4 :
    m9t02_04bbabb_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_5 :
    m9t02_04bbabb_odBoxOk 16
      ⟨73, 75, 4, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_6 :
    m9t02_04bbabb_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_7 :
    m9t02_04bbabb_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_8 :
    m9t02_04bbabb_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_9 :
    m9t02_04bbabb_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_10 :
    m9t02_04bbabb_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_11 :
    m9t02_04bbabb_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_12 :
    m9t02_04bbabb_odBoxOk 16
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_13 :
    m9t02_04bbabb_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_14 :
    m9t02_04bbabb_odBoxOk 16
      ⟨91, 95, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_15 :
    m9t02_04bbabb_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_16 :
    m9t02_04bbabb_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_17 :
    m9t02_04bbabb_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_18 :
    m9t02_04bbabb_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_19 :
    m9t02_04bbabb_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_20 :
    m9t02_04bbabb_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_21 :
    m9t02_04bbabb_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_22 :
    m9t02_04bbabb_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_23 :
    m9t02_04bbabb_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_24 :
    m9t02_04bbabb_odBoxOk 16
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_25 :
    m9t02_04bbabb_odBoxOk 16
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_26 :
    m9t02_04bbabb_odBoxOk 16
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_27 :
    m9t02_04bbabb_odBoxOk 16
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_28 :
    m9t02_04bbabb_odBoxOk 16
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_29 :
    m9t02_04bbabb_odBoxOk 16
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_30 :
    m9t02_04bbabb_odBoxOk 16
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_31 :
    m9t02_04bbabb_odBoxOk 16
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od16_32 :
    m9t02_04bbabb_odBoxOk 16
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 16
      48 1 17 1 m9t02_04bbabb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od16_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od17_0 :
    m9t02_04bbabb_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_1 :
    m9t02_04bbabb_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_2 :
    m9t02_04bbabb_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_3 :
    m9t02_04bbabb_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_4 :
    m9t02_04bbabb_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_5 :
    m9t02_04bbabb_odBoxOk 17
      ⟨77, 79, 4, 29, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_6 :
    m9t02_04bbabb_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_7 :
    m9t02_04bbabb_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_8 :
    m9t02_04bbabb_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_9 :
    m9t02_04bbabb_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_10 :
    m9t02_04bbabb_odBoxOk 17
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_11 :
    m9t02_04bbabb_odBoxOk 17
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_12 :
    m9t02_04bbabb_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_13 :
    m9t02_04bbabb_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_14 :
    m9t02_04bbabb_odBoxOk 17
      ⟨95, 99, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_15 :
    m9t02_04bbabb_odBoxOk 17
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_16 :
    m9t02_04bbabb_odBoxOk 17
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_17 :
    m9t02_04bbabb_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_18 :
    m9t02_04bbabb_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_19 :
    m9t02_04bbabb_odBoxOk 17
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_20 :
    m9t02_04bbabb_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_21 :
    m9t02_04bbabb_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_22 :
    m9t02_04bbabb_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_23 :
    m9t02_04bbabb_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_24 :
    m9t02_04bbabb_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_25 :
    m9t02_04bbabb_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_26 :
    m9t02_04bbabb_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_27 :
    m9t02_04bbabb_odBoxOk 17
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_28 :
    m9t02_04bbabb_odBoxOk 17
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_29 :
    m9t02_04bbabb_odBoxOk 17
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_30 :
    m9t02_04bbabb_odBoxOk 17
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_31 :
    m9t02_04bbabb_odBoxOk 17
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od17_32 :
    m9t02_04bbabb_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 17
      48 1 18 1 m9t02_04bbabb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od17_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od18_0 :
    m9t02_04bbabb_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_1 :
    m9t02_04bbabb_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_2 :
    m9t02_04bbabb_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_3 :
    m9t02_04bbabb_odBoxOk 18
      ⟨79, 81, 4, 29, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_4 :
    m9t02_04bbabb_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_5 :
    m9t02_04bbabb_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_6 :
    m9t02_04bbabb_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_7 :
    m9t02_04bbabb_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_8 :
    m9t02_04bbabb_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_9 :
    m9t02_04bbabb_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_10 :
    m9t02_04bbabb_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_11 :
    m9t02_04bbabb_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_12 :
    m9t02_04bbabb_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_13 :
    m9t02_04bbabb_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_14 :
    m9t02_04bbabb_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_15 :
    m9t02_04bbabb_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_16 :
    m9t02_04bbabb_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_17 :
    m9t02_04bbabb_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_18 :
    m9t02_04bbabb_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_19 :
    m9t02_04bbabb_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_20 :
    m9t02_04bbabb_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_21 :
    m9t02_04bbabb_odBoxOk 18
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_22 :
    m9t02_04bbabb_odBoxOk 18
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_23 :
    m9t02_04bbabb_odBoxOk 18
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_24 :
    m9t02_04bbabb_odBoxOk 18
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_25 :
    m9t02_04bbabb_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_26 :
    m9t02_04bbabb_odBoxOk 18
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_27 :
    m9t02_04bbabb_odBoxOk 18
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od18_28 :
    m9t02_04bbabb_odBoxOk 18
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 18
      48 1 19 1 m9t02_04bbabb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od18_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od19_0 :
    m9t02_04bbabb_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_1 :
    m9t02_04bbabb_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_2 :
    m9t02_04bbabb_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_3 :
    m9t02_04bbabb_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_4 :
    m9t02_04bbabb_odBoxOk 19
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_5 :
    m9t02_04bbabb_odBoxOk 19
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_6 :
    m9t02_04bbabb_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_7 :
    m9t02_04bbabb_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_8 :
    m9t02_04bbabb_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_9 :
    m9t02_04bbabb_odBoxOk 19
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_10 :
    m9t02_04bbabb_odBoxOk 19
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_11 :
    m9t02_04bbabb_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_12 :
    m9t02_04bbabb_odBoxOk 19
      ⟨25, 26, 1, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_13 :
    m9t02_04bbabb_odBoxOk 19
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_14 :
    m9t02_04bbabb_odBoxOk 19
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_15 :
    m9t02_04bbabb_odBoxOk 19
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_16 :
    m9t02_04bbabb_odBoxOk 19
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_17 :
    m9t02_04bbabb_odBoxOk 19
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_18 :
    m9t02_04bbabb_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_19 :
    m9t02_04bbabb_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_20 :
    m9t02_04bbabb_odBoxOk 19
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_21 :
    m9t02_04bbabb_odBoxOk 19
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_22 :
    m9t02_04bbabb_odBoxOk 19
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_23 :
    m9t02_04bbabb_odBoxOk 19
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_24 :
    m9t02_04bbabb_odBoxOk 19
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_25 :
    m9t02_04bbabb_odBoxOk 19
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_26 :
    m9t02_04bbabb_odBoxOk 19
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_27 :
    m9t02_04bbabb_odBoxOk 19
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_28 :
    m9t02_04bbabb_odBoxOk 19
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_29 :
    m9t02_04bbabb_odBoxOk 19
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od19_30 :
    m9t02_04bbabb_odBoxOk 19
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 19
      48 1 20 1 m9t02_04bbabb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od19_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od20_0 :
    m9t02_04bbabb_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_1 :
    m9t02_04bbabb_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_2 :
    m9t02_04bbabb_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_3 :
    m9t02_04bbabb_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_4 :
    m9t02_04bbabb_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_5 :
    m9t02_04bbabb_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_6 :
    m9t02_04bbabb_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_7 :
    m9t02_04bbabb_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_8 :
    m9t02_04bbabb_odBoxOk 20
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_9 :
    m9t02_04bbabb_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_10 :
    m9t02_04bbabb_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_11 :
    m9t02_04bbabb_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_12 :
    m9t02_04bbabb_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_13 :
    m9t02_04bbabb_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_14 :
    m9t02_04bbabb_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_15 :
    m9t02_04bbabb_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_16 :
    m9t02_04bbabb_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_17 :
    m9t02_04bbabb_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_18 :
    m9t02_04bbabb_odBoxOk 20
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_19 :
    m9t02_04bbabb_odBoxOk 20
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_20 :
    m9t02_04bbabb_odBoxOk 20
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_21 :
    m9t02_04bbabb_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_22 :
    m9t02_04bbabb_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_23 :
    m9t02_04bbabb_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od20_24 :
    m9t02_04bbabb_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 20
      48 1 21 1 m9t02_04bbabb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od20_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od21_0 :
    m9t02_04bbabb_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_1 :
    m9t02_04bbabb_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_2 :
    m9t02_04bbabb_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_3 :
    m9t02_04bbabb_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_4 :
    m9t02_04bbabb_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_5 :
    m9t02_04bbabb_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_6 :
    m9t02_04bbabb_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_7 :
    m9t02_04bbabb_odBoxOk 21
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_8 :
    m9t02_04bbabb_odBoxOk 21
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_9 :
    m9t02_04bbabb_odBoxOk 21
      ⟨105, 109, 4, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_10 :
    m9t02_04bbabb_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_11 :
    m9t02_04bbabb_odBoxOk 21
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_12 :
    m9t02_04bbabb_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_13 :
    m9t02_04bbabb_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_14 :
    m9t02_04bbabb_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_15 :
    m9t02_04bbabb_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_16 :
    m9t02_04bbabb_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_17 :
    m9t02_04bbabb_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_18 :
    m9t02_04bbabb_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_19 :
    m9t02_04bbabb_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_20 :
    m9t02_04bbabb_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_21 :
    m9t02_04bbabb_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_22 :
    m9t02_04bbabb_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_23 :
    m9t02_04bbabb_odBoxOk 21
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_24 :
    m9t02_04bbabb_odBoxOk 21
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_25 :
    m9t02_04bbabb_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od21_26 :
    m9t02_04bbabb_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 21
      48 1 22 1 m9t02_04bbabb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od21_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t02_04bbabb_od22_0 :
    m9t02_04bbabb_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_1 :
    m9t02_04bbabb_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_2 :
    m9t02_04bbabb_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_3 :
    m9t02_04bbabb_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_4 :
    m9t02_04bbabb_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_5 :
    m9t02_04bbabb_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_6 :
    m9t02_04bbabb_odBoxOk 22
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_7 :
    m9t02_04bbabb_odBoxOk 22
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_8 :
    m9t02_04bbabb_odBoxOk 22
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_9 :
    m9t02_04bbabb_odBoxOk 22
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_10 :
    m9t02_04bbabb_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_11 :
    m9t02_04bbabb_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_12 :
    m9t02_04bbabb_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_13 :
    m9t02_04bbabb_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_14 :
    m9t02_04bbabb_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_15 :
    m9t02_04bbabb_odBoxOk 22
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_16 :
    m9t02_04bbabb_odBoxOk 22
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_17 :
    m9t02_04bbabb_odBoxOk 22
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_18 :
    m9t02_04bbabb_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_19 :
    m9t02_04bbabb_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_20 :
    m9t02_04bbabb_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od22_21 :
    m9t02_04bbabb_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_04bbabb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 22
      48 1 23 1 m9t02_04bbabb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od22_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
