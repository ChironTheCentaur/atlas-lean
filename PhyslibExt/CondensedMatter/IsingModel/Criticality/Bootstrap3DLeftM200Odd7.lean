/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Odd Continuum Chunk 7 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..11]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_od8_0 :
    lm200_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od8_1 :
    lm200_odBoxOk 8 ⟨74, 75, 8, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od8_2 :
    lm200_odBoxOk 8 ⟨75, 76, 8, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od8_3 :
    lm200_odBoxOk 8 ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_4 :
    lm200_odBoxOk 8 ⟨77, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_5 :
    lm200_odBoxOk 8 ⟨79, 81, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_6 :
    lm200_odBoxOk 8 ⟨81, 83, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_7 :
    lm200_odBoxOk 8 ⟨83, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_8 :
    lm200_odBoxOk 8 ⟨85, 89, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_9 :
    lm200_odBoxOk 8 ⟨89, 93, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_10 :
    lm200_odBoxOk 8 ⟨93, 97, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_11 :
    lm200_odBoxOk 8 ⟨97, 101, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_12 :
    lm200_odBoxOk 8 ⟨101, 105, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_13 :
    lm200_odBoxOk 8 ⟨105, 109, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_14 :
    lm200_odBoxOk 8 ⟨109, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_15 :
    lm200_odBoxOk 8 ⟨113, 121, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_16 :
    lm200_odBoxOk 8 ⟨121, 129, 8, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_17 :
    lm200_odBoxOk 8 ⟨129, 137, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_18 :
    lm200_odBoxOk 8 ⟨137, 145, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_19 :
    lm200_odBoxOk 8 ⟨145, 153, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_20 :
    lm200_odBoxOk 8 ⟨153, 161, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_21 :
    lm200_odBoxOk 8 ⟨161, 169, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_22 :
    lm200_odBoxOk 8 ⟨169, 177, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_23 :
    lm200_odBoxOk 8 ⟨177, 185, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_24 :
    lm200_odBoxOk 8 ⟨185, 193, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_25 :
    lm200_odBoxOk 8 ⟨193, 209, 8, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_26 :
    lm200_odBoxOk 8 ⟨209, 225, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_27 :
    lm200_odBoxOk 8 ⟨225, 241, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_28 :
    lm200_odBoxOk 8 ⟨241, 257, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_29 :
    lm200_odBoxOk 8 ⟨257, 273, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_30 :
    lm200_odBoxOk 8 ⟨273, 289, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_31 :
    lm200_odBoxOk 8 ⟨578, 609, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od8_32 :
    lm200_odBoxOk 8 ⟨609, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm200_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_pPos lm200_pNeg
      lm200_pPosCol lm200_pNegCol 1006 1009 2180 2205 2000 8
      40 1 9 1 lm200_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od8_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm200_od9_0 :
    lm200_odBoxOk 9 ⟨20, 21, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm200_od9_1 :
    lm200_odBoxOk 9 ⟨42, 43, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_2 :
    lm200_odBoxOk 9 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_3 :
    lm200_odBoxOk 9 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_4 :
    lm200_odBoxOk 9 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_5 :
    lm200_odBoxOk 9 ⟨49, 51, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_6 :
    lm200_odBoxOk 9 ⟨51, 55, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_7 :
    lm200_odBoxOk 9 ⟨55, 59, 4, 27, 12, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_8 :
    lm200_odBoxOk 9 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_9 :
    lm200_odBoxOk 9 ⟨63, 67, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_10 :
    lm200_odBoxOk 9 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_11 :
    lm200_odBoxOk 9 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_12 :
    lm200_odBoxOk 9 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_13 :
    lm200_odBoxOk 9 ⟨79, 87, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_14 :
    lm200_odBoxOk 9 ⟨87, 95, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_15 :
    lm200_odBoxOk 9 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_16 :
    lm200_odBoxOk 9 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_17 :
    lm200_odBoxOk 9 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_18 :
    lm200_odBoxOk 9 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_19 :
    lm200_odBoxOk 9 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_20 :
    lm200_odBoxOk 9 ⟨135, 151, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od9_21 :
    lm200_odBoxOk 9 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm200_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_pPos lm200_pNeg
      lm200_pPosCol lm200_pNegCol 1006 1009 2180 2205 2000 9
      40 1 10 1 lm200_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od9_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm200_od10_0 :
    lm200_odBoxOk 10 ⟨44, 45, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od10_1 :
    lm200_odBoxOk 10 ⟨45, 46, 4, 29, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm200_od10_2 :
    lm200_odBoxOk 10 ⟨46, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_3 :
    lm200_odBoxOk 10 ⟨47, 48, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_4 :
    lm200_odBoxOk 10 ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_5 :
    lm200_odBoxOk 10 ⟨49, 51, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_6 :
    lm200_odBoxOk 10 ⟨51, 53, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_7 :
    lm200_odBoxOk 10 ⟨53, 55, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_8 :
    lm200_odBoxOk 10 ⟨55, 57, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_9 :
    lm200_odBoxOk 10 ⟨57, 59, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_10 :
    lm200_odBoxOk 10 ⟨59, 61, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_11 :
    lm200_odBoxOk 10 ⟨61, 63, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_12 :
    lm200_odBoxOk 10 ⟨63, 67, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_13 :
    lm200_odBoxOk 10 ⟨67, 71, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_14 :
    lm200_odBoxOk 10 ⟨71, 75, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_15 :
    lm200_odBoxOk 10 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_16 :
    lm200_odBoxOk 10 ⟨79, 83, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_17 :
    lm200_odBoxOk 10 ⟨83, 87, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_18 :
    lm200_odBoxOk 10 ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_19 :
    lm200_odBoxOk 10 ⟨91, 95, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_20 :
    lm200_odBoxOk 10 ⟨95, 99, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_21 :
    lm200_odBoxOk 10 ⟨99, 107, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_22 :
    lm200_odBoxOk 10 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_23 :
    lm200_odBoxOk 10 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_24 :
    lm200_odBoxOk 10 ⟨123, 131, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_25 :
    lm200_odBoxOk 10 ⟨131, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_26 :
    lm200_odBoxOk 10 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od10_27 :
    lm200_odBoxOk 10 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm200_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_pPos lm200_pNeg
      lm200_pPosCol lm200_pNegCol 1006 1009 2180 2205 2000 10
      40 1 11 1 lm200_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od10_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm200_od11_0 :
    lm200_odBoxOk 11 ⟨24, 25, 2, 28, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm200_od11_1 :
    lm200_odBoxOk 11 ⟨25, 26, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_2 :
    lm200_odBoxOk 11 ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_3 :
    lm200_odBoxOk 11 ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_4 :
    lm200_odBoxOk 11 ⟨14, 15, 1, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_5 :
    lm200_odBoxOk 11 ⟨15, 16, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_6 :
    lm200_odBoxOk 11 ⟨16, 17, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_7 :
    lm200_odBoxOk 11 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_8 :
    lm200_odBoxOk 11 ⟨18, 19, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_9 :
    lm200_odBoxOk 11 ⟨19, 20, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_10 :
    lm200_odBoxOk 11 ⟨20, 22, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_11 :
    lm200_odBoxOk 11 ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_12 :
    lm200_odBoxOk 11 ⟨24, 26, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_13 :
    lm200_odBoxOk 11 ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_14 :
    lm200_odBoxOk 11 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_15 :
    lm200_odBoxOk 11 ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_16 :
    lm200_odBoxOk 11 ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_17 :
    lm200_odBoxOk 11 ⟨34, 38, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm200_od11_18 :
    lm200_odBoxOk 11 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm200_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_pPos lm200_pNeg
      lm200_pPosCol lm200_pNegCol 1006 1009 2180 2205 2000 11
      40 1 12 1 lm200_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm200_od11_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
