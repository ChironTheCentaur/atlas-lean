/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05baCore

/-!
# Mixed Odd Continuum Chunk 6 for `[0.501875, 0.5030] x [1.14475, 1.147375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..9]` for `lm1Cap05ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap05ba_od6_0 :
    lm1Cap05ba_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_1 :
    lm1Cap05ba_odBoxOk 6 ⟨114, 115, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_2 :
    lm1Cap05ba_odBoxOk 6 ⟨115, 116, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_3 :
    lm1Cap05ba_odBoxOk 6 ⟨116, 117, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_4 :
    lm1Cap05ba_odBoxOk 6 ⟨234, 235, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_5 :
    lm1Cap05ba_odBoxOk 6 ⟨235, 236, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_6 :
    lm1Cap05ba_odBoxOk 6 ⟨236, 237, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_7 :
    lm1Cap05ba_odBoxOk 6 ⟨237, 239, 32, 33, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_8 :
    lm1Cap05ba_odBoxOk 6 ⟨239, 241, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_9 :
    lm1Cap05ba_odBoxOk 6 ⟨241, 243, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_10 :
    lm1Cap05ba_odBoxOk 6 ⟨243, 247, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_11 :
    lm1Cap05ba_odBoxOk 6 ⟨247, 251, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_12 :
    lm1Cap05ba_odBoxOk 6 ⟨251, 255, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_13 :
    lm1Cap05ba_odBoxOk 6 ⟨255, 263, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_14 :
    lm1Cap05ba_odBoxOk 6 ⟨263, 271, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_15 :
    lm1Cap05ba_odBoxOk 6 ⟨271, 279, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_16 :
    lm1Cap05ba_odBoxOk 6 ⟨279, 287, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_17 :
    lm1Cap05ba_odBoxOk 6 ⟨287, 303, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_18 :
    lm1Cap05ba_odBoxOk 6 ⟨303, 319, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_19 :
    lm1Cap05ba_odBoxOk 6 ⟨319, 335, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_20 :
    lm1Cap05ba_odBoxOk 6 ⟨335, 351, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_21 :
    lm1Cap05ba_odBoxOk 6 ⟨351, 367, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_22 :
    lm1Cap05ba_odBoxOk 6 ⟨367, 383, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_23 :
    lm1Cap05ba_odBoxOk 6 ⟨383, 399, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_24 :
    lm1Cap05ba_odBoxOk 6 ⟨399, 431, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_25 :
    lm1Cap05ba_odBoxOk 6 ⟨431, 463, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_26 :
    lm1Cap05ba_odBoxOk 6 ⟨463, 495, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_27 :
    lm1Cap05ba_odBoxOk 6 ⟨495, 527, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_28 :
    lm1Cap05ba_odBoxOk 6 ⟨527, 559, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_29 :
    lm1Cap05ba_odBoxOk 6 ⟨559, 591, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_30 :
    lm1Cap05ba_odBoxOk 6 ⟨591, 623, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_31 :
    lm1Cap05ba_odBoxOk 6 ⟨623, 655, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_32 :
    lm1Cap05ba_odBoxOk 6 ⟨655, 719, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_33 :
    lm1Cap05ba_odBoxOk 6 ⟨719, 783, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_34 :
    lm1Cap05ba_odBoxOk 6 ⟨783, 847, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_35 :
    lm1Cap05ba_odBoxOk 6 ⟨847, 911, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_36 :
    lm1Cap05ba_odBoxOk 6 ⟨911, 975, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_37 :
    lm1Cap05ba_odBoxOk 6 ⟨975, 1039, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_38 :
    lm1Cap05ba_odBoxOk 6 ⟨1039, 1103, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_39 :
    lm1Cap05ba_odBoxOk 6 ⟨1103, 1167, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od6_40 :
    lm1Cap05ba_odBoxOk 6 ⟨1167, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_pPos lm1Cap05ba_pNeg
      lm1Cap05ba_pPosCol lm1Cap05ba_pNegCol 4015 4024 9158 9179 8000 6
      40 1 7 1 lm1Cap05ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od6_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_od7_0 :
    lm1Cap05ba_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_1 :
    lm1Cap05ba_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_2 :
    lm1Cap05ba_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_3 :
    lm1Cap05ba_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_4 :
    lm1Cap05ba_odBoxOk 7 ⟨36, 37, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_5 :
    lm1Cap05ba_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_6 :
    lm1Cap05ba_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_7 :
    lm1Cap05ba_odBoxOk 7 ⟨41, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_8 :
    lm1Cap05ba_odBoxOk 7 ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_9 :
    lm1Cap05ba_odBoxOk 7 ⟨45, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_10 :
    lm1Cap05ba_odBoxOk 7 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_11 :
    lm1Cap05ba_odBoxOk 7 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_12 :
    lm1Cap05ba_odBoxOk 7 ⟨51, 55, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_13 :
    lm1Cap05ba_odBoxOk 7 ⟨55, 59, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_14 :
    lm1Cap05ba_odBoxOk 7 ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_15 :
    lm1Cap05ba_odBoxOk 7 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_16 :
    lm1Cap05ba_odBoxOk 7 ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_17 :
    lm1Cap05ba_odBoxOk 7 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_18 :
    lm1Cap05ba_odBoxOk 7 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_19 :
    lm1Cap05ba_odBoxOk 7 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_20 :
    lm1Cap05ba_odBoxOk 7 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_21 :
    lm1Cap05ba_odBoxOk 7 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_22 :
    lm1Cap05ba_odBoxOk 7 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_23 :
    lm1Cap05ba_odBoxOk 7 ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_24 :
    lm1Cap05ba_odBoxOk 7 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_25 :
    lm1Cap05ba_odBoxOk 7 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_26 :
    lm1Cap05ba_odBoxOk 7 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od7_27 :
    lm1Cap05ba_odBoxOk 7 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_pPos lm1Cap05ba_pNeg
      lm1Cap05ba_pPosCol lm1Cap05ba_pNegCol 4015 4024 9158 9179 8000 7
      40 1 8 1 lm1Cap05ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_od8_0 :
    lm1Cap05ba_odBoxOk 8 ⟨36, 37, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_1 :
    lm1Cap05ba_odBoxOk 8 ⟨37, 38, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_2 :
    lm1Cap05ba_odBoxOk 8 ⟨38, 39, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_3 :
    lm1Cap05ba_odBoxOk 8 ⟨39, 40, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_4 :
    lm1Cap05ba_odBoxOk 8 ⟨40, 41, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_5 :
    lm1Cap05ba_odBoxOk 8 ⟨41, 42, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_6 :
    lm1Cap05ba_odBoxOk 8 ⟨21, 22, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_7 :
    lm1Cap05ba_odBoxOk 8 ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_8 :
    lm1Cap05ba_odBoxOk 8 ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_9 :
    lm1Cap05ba_odBoxOk 8 ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_10 :
    lm1Cap05ba_odBoxOk 8 ⟨25, 26, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_11 :
    lm1Cap05ba_odBoxOk 8 ⟨26, 27, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_12 :
    lm1Cap05ba_odBoxOk 8 ⟨27, 29, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_13 :
    lm1Cap05ba_odBoxOk 8 ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_14 :
    lm1Cap05ba_odBoxOk 8 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_15 :
    lm1Cap05ba_odBoxOk 8 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_16 :
    lm1Cap05ba_odBoxOk 8 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_17 :
    lm1Cap05ba_odBoxOk 8 ⟨37, 39, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_18 :
    lm1Cap05ba_odBoxOk 8 ⟨39, 41, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_19 :
    lm1Cap05ba_odBoxOk 8 ⟨41, 43, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_20 :
    lm1Cap05ba_odBoxOk 8 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_21 :
    lm1Cap05ba_odBoxOk 8 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_22 :
    lm1Cap05ba_odBoxOk 8 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_23 :
    lm1Cap05ba_odBoxOk 8 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_24 :
    lm1Cap05ba_odBoxOk 8 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_25 :
    lm1Cap05ba_odBoxOk 8 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_26 :
    lm1Cap05ba_odBoxOk 8 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_27 :
    lm1Cap05ba_odBoxOk 8 ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od8_28 :
    lm1Cap05ba_odBoxOk 8 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_pPos lm1Cap05ba_pNeg
      lm1Cap05ba_pPosCol lm1Cap05ba_pNegCol 4015 4024 9158 9179 8000 8
      40 1 9 1 lm1Cap05ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od8_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Cap05ba_od9_0 :
    lm1Cap05ba_odBoxOk 9 ⟨20, 21, 2, 30, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_1 :
    lm1Cap05ba_odBoxOk 9 ⟨42, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_2 :
    lm1Cap05ba_odBoxOk 9 ⟨43, 45, 4, 30, 12, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_3 :
    lm1Cap05ba_odBoxOk 9 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_4 :
    lm1Cap05ba_odBoxOk 9 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_5 :
    lm1Cap05ba_odBoxOk 9 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_6 :
    lm1Cap05ba_odBoxOk 9 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_7 :
    lm1Cap05ba_odBoxOk 9 ⟨53, 57, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_8 :
    lm1Cap05ba_odBoxOk 9 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_9 :
    lm1Cap05ba_odBoxOk 9 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_10 :
    lm1Cap05ba_odBoxOk 9 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_11 :
    lm1Cap05ba_odBoxOk 9 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_12 :
    lm1Cap05ba_odBoxOk 9 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_13 :
    lm1Cap05ba_odBoxOk 9 ⟨77, 81, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_14 :
    lm1Cap05ba_odBoxOk 9 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_15 :
    lm1Cap05ba_odBoxOk 9 ⟨89, 97, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_16 :
    lm1Cap05ba_odBoxOk 9 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_17 :
    lm1Cap05ba_odBoxOk 9 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_18 :
    lm1Cap05ba_odBoxOk 9 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_19 :
    lm1Cap05ba_odBoxOk 9 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_20 :
    lm1Cap05ba_odBoxOk 9 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_21 :
    lm1Cap05ba_odBoxOk 9 ⟨137, 153, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap05ba_od9_22 :
    lm1Cap05ba_odBoxOk 9 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap05ba_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap05ba_pPos lm1Cap05ba_pNeg
      lm1Cap05ba_pPosCol lm1Cap05ba_pNegCol 4015 4024 9158 9179 8000 9
      40 1 10 1 lm1Cap05ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap05ba_od9_22 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
