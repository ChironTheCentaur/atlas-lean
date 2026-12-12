/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A13bCore

/-!
# Mixed Odd Chunk 4 for `[0.5105,0.512]x[1.195,1.2]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..12]` for `m5a_13b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_13b_od6_0 :
    m5a_13b_odBoxOk 6
      ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_1 :
    m5a_13b_odBoxOk 6
      ⟨114, 115, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_2 :
    m5a_13b_odBoxOk 6
      ⟨115, 116, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_3 :
    m5a_13b_odBoxOk 6
      ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_4 :
    m5a_13b_odBoxOk 6
      ⟨117, 118, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_5 :
    m5a_13b_odBoxOk 6
      ⟨118, 119, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_6 :
    m5a_13b_odBoxOk 6
      ⟨119, 120, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_7 :
    m5a_13b_odBoxOk 6
      ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_8 :
    m5a_13b_odBoxOk 6
      ⟨121, 123, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_9 :
    m5a_13b_odBoxOk 6
      ⟨123, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_10 :
    m5a_13b_odBoxOk 6
      ⟨125, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_11 :
    m5a_13b_odBoxOk 6
      ⟨127, 131, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_12 :
    m5a_13b_odBoxOk 6
      ⟨131, 135, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_13 :
    m5a_13b_odBoxOk 6
      ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_14 :
    m5a_13b_odBoxOk 6
      ⟨139, 143, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_15 :
    m5a_13b_odBoxOk 6
      ⟨143, 147, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_16 :
    m5a_13b_odBoxOk 6
      ⟨147, 155, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_17 :
    m5a_13b_odBoxOk 6
      ⟨155, 163, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_18 :
    m5a_13b_odBoxOk 6
      ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_19 :
    m5a_13b_odBoxOk 6
      ⟨171, 179, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_20 :
    m5a_13b_odBoxOk 6
      ⟨179, 187, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_21 :
    m5a_13b_odBoxOk 6
      ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_22 :
    m5a_13b_odBoxOk 6
      ⟨195, 203, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_23 :
    m5a_13b_odBoxOk 6
      ⟨203, 219, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_24 :
    m5a_13b_odBoxOk 6
      ⟨219, 235, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_25 :
    m5a_13b_odBoxOk 6
      ⟨235, 251, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_26 :
    m5a_13b_odBoxOk 6
      ⟨251, 267, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_27 :
    m5a_13b_odBoxOk 6
      ⟨267, 283, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_28 :
    m5a_13b_odBoxOk 6
      ⟨283, 299, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_29 :
    m5a_13b_odBoxOk 6
      ⟨299, 315, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_30 :
    m5a_13b_odBoxOk 6
      ⟨315, 331, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_31 :
    m5a_13b_odBoxOk 6
      ⟨331, 363, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_32 :
    m5a_13b_odBoxOk 6
      ⟨363, 395, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_33 :
    m5a_13b_odBoxOk 6
      ⟨395, 427, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_34 :
    m5a_13b_odBoxOk 6
      ⟨427, 459, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_35 :
    m5a_13b_odBoxOk 6
      ⟨459, 491, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_36 :
    m5a_13b_odBoxOk 6
      ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_37 :
    m5a_13b_odBoxOk 6
      ⟨523, 555, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_38 :
    m5a_13b_odBoxOk 6
      ⟨555, 587, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od6_39 :
    m5a_13b_odBoxOk 6
      ⟨587, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 6
      40 1 7 1 m5a_13b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od6_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od7_0 :
    m5a_13b_odBoxOk 7
      ⟨32, 33, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_1 :
    m5a_13b_odBoxOk 7
      ⟨33, 34, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_2 :
    m5a_13b_odBoxOk 7
      ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_3 :
    m5a_13b_odBoxOk 7
      ⟨69, 70, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_4 :
    m5a_13b_odBoxOk 7
      ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_5 :
    m5a_13b_odBoxOk 7
      ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_6 :
    m5a_13b_odBoxOk 7
      ⟨37, 38, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_7 :
    m5a_13b_odBoxOk 7
      ⟨19, 20, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_8 :
    m5a_13b_odBoxOk 7
      ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_9 :
    m5a_13b_odBoxOk 7
      ⟨21, 22, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_10 :
    m5a_13b_odBoxOk 7
      ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_11 :
    m5a_13b_odBoxOk 7
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_12 :
    m5a_13b_odBoxOk 7
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_13 :
    m5a_13b_odBoxOk 7
      ⟨25, 27, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_14 :
    m5a_13b_odBoxOk 7
      ⟨27, 29, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_15 :
    m5a_13b_odBoxOk 7
      ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_16 :
    m5a_13b_odBoxOk 7
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_17 :
    m5a_13b_odBoxOk 7
      ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_18 :
    m5a_13b_odBoxOk 7
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_19 :
    m5a_13b_odBoxOk 7
      ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_20 :
    m5a_13b_odBoxOk 7
      ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_21 :
    m5a_13b_odBoxOk 7
      ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_22 :
    m5a_13b_odBoxOk 7
      ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_23 :
    m5a_13b_odBoxOk 7
      ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_24 :
    m5a_13b_odBoxOk 7
      ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_25 :
    m5a_13b_odBoxOk 7
      ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_26 :
    m5a_13b_odBoxOk 7
      ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od7_27 :
    m5a_13b_odBoxOk 7
      ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 7
      40 1 8 1 m5a_13b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od8_0 :
    m5a_13b_odBoxOk 8
      ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_1 :
    m5a_13b_odBoxOk 8
      ⟨37, 38, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_2 :
    m5a_13b_odBoxOk 8
      ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_3 :
    m5a_13b_odBoxOk 8
      ⟨77, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_4 :
    m5a_13b_odBoxOk 8
      ⟨79, 81, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_5 :
    m5a_13b_odBoxOk 8
      ⟨81, 83, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_6 :
    m5a_13b_odBoxOk 8
      ⟨83, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_7 :
    m5a_13b_odBoxOk 8
      ⟨85, 89, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_8 :
    m5a_13b_odBoxOk 8
      ⟨89, 93, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_9 :
    m5a_13b_odBoxOk 8
      ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_10 :
    m5a_13b_odBoxOk 8
      ⟨97, 101, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_11 :
    m5a_13b_odBoxOk 8
      ⟨101, 105, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_12 :
    m5a_13b_odBoxOk 8
      ⟨105, 109, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_13 :
    m5a_13b_odBoxOk 8
      ⟨109, 117, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_14 :
    m5a_13b_odBoxOk 8
      ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_15 :
    m5a_13b_odBoxOk 8
      ⟨125, 133, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_16 :
    m5a_13b_odBoxOk 8
      ⟨133, 141, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_17 :
    m5a_13b_odBoxOk 8
      ⟨141, 149, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_18 :
    m5a_13b_odBoxOk 8
      ⟨149, 157, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_19 :
    m5a_13b_odBoxOk 8
      ⟨157, 165, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_20 :
    m5a_13b_odBoxOk 8
      ⟨165, 173, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_21 :
    m5a_13b_odBoxOk 8
      ⟨173, 189, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_22 :
    m5a_13b_odBoxOk 8
      ⟨189, 205, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_23 :
    m5a_13b_odBoxOk 8
      ⟨205, 221, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_24 :
    m5a_13b_odBoxOk 8
      ⟨221, 237, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_25 :
    m5a_13b_odBoxOk 8
      ⟨237, 253, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_26 :
    m5a_13b_odBoxOk 8
      ⟨253, 269, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_27 :
    m5a_13b_odBoxOk 8
      ⟨269, 285, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_28 :
    m5a_13b_odBoxOk 8
      ⟨285, 301, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od8_29 :
    m5a_13b_odBoxOk 8
      ⟨301, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 8
      40 1 9 1 m5a_13b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od8_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od9_0 :
    m5a_13b_odBoxOk 9
      ⟨40, 41, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_1 :
    m5a_13b_odBoxOk 9
      ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_2 :
    m5a_13b_odBoxOk 9
      ⟨42, 43, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_3 :
    m5a_13b_odBoxOk 9
      ⟨43, 44, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_4 :
    m5a_13b_odBoxOk 9
      ⟨22, 23, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_5 :
    m5a_13b_odBoxOk 9
      ⟨23, 24, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_6 :
    m5a_13b_odBoxOk 9
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_7 :
    m5a_13b_odBoxOk 9
      ⟨25, 26, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_8 :
    m5a_13b_odBoxOk 9
      ⟨13, 14, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_9 :
    m5a_13b_odBoxOk 9
      ⟨14, 15, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_10 :
    m5a_13b_odBoxOk 9
      ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_11 :
    m5a_13b_odBoxOk 9
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_12 :
    m5a_13b_odBoxOk 9
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_13 :
    m5a_13b_odBoxOk 9
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_14 :
    m5a_13b_odBoxOk 9
      ⟨19, 21, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_15 :
    m5a_13b_odBoxOk 9
      ⟨21, 23, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_16 :
    m5a_13b_odBoxOk 9
      ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_17 :
    m5a_13b_odBoxOk 9
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_18 :
    m5a_13b_odBoxOk 9
      ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_19 :
    m5a_13b_odBoxOk 9
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_20 :
    m5a_13b_odBoxOk 9
      ⟨31, 35, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_21 :
    m5a_13b_odBoxOk 9
      ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od9_22 :
    m5a_13b_odBoxOk 9
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 9
      40 1 10 1 m5a_13b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od10_0 :
    m5a_13b_odBoxOk 10
      ⟨44, 45, 4, 29, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_1 :
    m5a_13b_odBoxOk 10
      ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_2 :
    m5a_13b_odBoxOk 10
      ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_3 :
    m5a_13b_odBoxOk 10
      ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_4 :
    m5a_13b_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_5 :
    m5a_13b_odBoxOk 10
      ⟨49, 50, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_6 :
    m5a_13b_odBoxOk 10
      ⟨25, 26, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_7 :
    m5a_13b_odBoxOk 10
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_8 :
    m5a_13b_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_9 :
    m5a_13b_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_10 :
    m5a_13b_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_11 :
    m5a_13b_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_12 :
    m5a_13b_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_13 :
    m5a_13b_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_14 :
    m5a_13b_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_15 :
    m5a_13b_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_16 :
    m5a_13b_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_17 :
    m5a_13b_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_18 :
    m5a_13b_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_19 :
    m5a_13b_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_20 :
    m5a_13b_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_21 :
    m5a_13b_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_22 :
    m5a_13b_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_23 :
    m5a_13b_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_24 :
    m5a_13b_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_25 :
    m5a_13b_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od10_26 :
    m5a_13b_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 10
      40 1 11 1 m5a_13b_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od11_0 :
    m5a_13b_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_1 :
    m5a_13b_odBoxOk 11
      ⟨49, 50, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_2 :
    m5a_13b_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_3 :
    m5a_13b_odBoxOk 11
      ⟨51, 52, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_4 :
    m5a_13b_odBoxOk 11
      ⟨26, 27, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_5 :
    m5a_13b_odBoxOk 11
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_6 :
    m5a_13b_odBoxOk 11
      ⟨14, 15, 1, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_7 :
    m5a_13b_odBoxOk 11
      ⟨15, 16, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_8 :
    m5a_13b_odBoxOk 11
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_9 :
    m5a_13b_odBoxOk 11
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_10 :
    m5a_13b_odBoxOk 11
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_11 :
    m5a_13b_odBoxOk 11
      ⟨19, 21, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_12 :
    m5a_13b_odBoxOk 11
      ⟨21, 23, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_13 :
    m5a_13b_odBoxOk 11
      ⟨23, 25, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_14 :
    m5a_13b_odBoxOk 11
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_15 :
    m5a_13b_odBoxOk 11
      ⟨27, 29, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_16 :
    m5a_13b_odBoxOk 11
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_17 :
    m5a_13b_odBoxOk 11
      ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_18 :
    m5a_13b_odBoxOk 11
      ⟨33, 37, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od11_19 :
    m5a_13b_odBoxOk 11
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 11
      40 1 12 1 m5a_13b_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od11_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_13b_od12_0 :
    m5a_13b_odBoxOk 12
      ⟨26, 27, 2, 27, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_1 :
    m5a_13b_odBoxOk 12
      ⟨54, 55, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_2 :
    m5a_13b_odBoxOk 12
      ⟨55, 56, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_3 :
    m5a_13b_odBoxOk 12
      ⟨28, 29, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_4 :
    m5a_13b_odBoxOk 12
      ⟨29, 30, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_5 :
    m5a_13b_odBoxOk 12
      ⟨30, 31, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_6 :
    m5a_13b_odBoxOk 12
      ⟨31, 32, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_7 :
    m5a_13b_odBoxOk 12
      ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_8 :
    m5a_13b_odBoxOk 12
      ⟨33, 34, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_9 :
    m5a_13b_odBoxOk 12
      ⟨17, 18, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_10 :
    m5a_13b_odBoxOk 12
      ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_11 :
    m5a_13b_odBoxOk 12
      ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_12 :
    m5a_13b_odBoxOk 12
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_13 :
    m5a_13b_odBoxOk 12
      ⟨21, 22, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_14 :
    m5a_13b_odBoxOk 12
      ⟨22, 23, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_15 :
    m5a_13b_odBoxOk 12
      ⟨23, 25, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_16 :
    m5a_13b_odBoxOk 12
      ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_17 :
    m5a_13b_odBoxOk 12
      ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_18 :
    m5a_13b_odBoxOk 12
      ⟨29, 31, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_19 :
    m5a_13b_odBoxOk 12
      ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_20 :
    m5a_13b_odBoxOk 12
      ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_21 :
    m5a_13b_odBoxOk 12
      ⟨35, 37, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13b_od12_22 :
    m5a_13b_odBoxOk 12
      ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13b_od12_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13b_pPos m5a_13b_pNeg m5a_13b_pPosCol m5a_13b_pNegCol
      1021 1024 2390 2400 2000 12
      40 1 13 1 m5a_13b_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13b_od12_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
