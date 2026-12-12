/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS40Core

/-!
# Single Spin Chunk 8 for `[0.50900, 0.50975] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..34]` for `ltS40` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS40_sp24_0 :
    ltS40_boxOk 24 ⟨200, 201, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_1 :
    ltS40_boxOk 24 ⟨201, 202, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_2 :
    ltS40_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_3 :
    ltS40_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_4 :
    ltS40_boxOk 24 ⟨204, 205, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_5 :
    ltS40_boxOk 24 ⟨205, 207, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_6 :
    ltS40_boxOk 24 ⟨207, 209, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_7 :
    ltS40_boxOk 24 ⟨209, 211, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_8 :
    ltS40_boxOk 24 ⟨211, 213, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_9 :
    ltS40_boxOk 24 ⟨213, 215, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_10 :
    ltS40_boxOk 24 ⟨215, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_11 :
    ltS40_boxOk 24 ⟨217, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_12 :
    ltS40_boxOk 24 ⟨219, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_13 :
    ltS40_boxOk 24 ⟨221, 223, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_14 :
    ltS40_boxOk 24 ⟨223, 225, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_15 :
    ltS40_boxOk 24 ⟨225, 229, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_16 :
    ltS40_boxOk 24 ⟨229, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_17 :
    ltS40_boxOk 24 ⟨233, 237, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_18 :
    ltS40_boxOk 24 ⟨237, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_19 :
    ltS40_boxOk 24 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_20 :
    ltS40_boxOk 24 ⟨245, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_21 :
    ltS40_boxOk 24 ⟨249, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_22 :
    ltS40_boxOk 24 ⟨253, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_23 :
    ltS40_boxOk 24 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_24 :
    ltS40_boxOk 24 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_25 :
    ltS40_boxOk 24 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_26 :
    ltS40_boxOk 24 ⟨269, 277, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_27 :
    ltS40_boxOk 24 ⟨277, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_28 :
    ltS40_boxOk 24 ⟨285, 293, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_29 :
    ltS40_boxOk 24 ⟨293, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_30 :
    ltS40_boxOk 24 ⟨301, 309, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_31 :
    ltS40_boxOk 24 ⟨309, 317, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_32 :
    ltS40_boxOk 24 ⟨317, 325, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_33 :
    ltS40_boxOk 24 ⟨325, 333, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_34 :
    ltS40_boxOk 24 ⟨333, 341, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_35 :
    ltS40_boxOk 24 ⟨341, 349, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_36 :
    ltS40_boxOk 24 ⟨349, 365, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_37 :
    ltS40_boxOk 24 ⟨365, 381, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_38 :
    ltS40_boxOk 24 ⟨381, 397, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_39 :
    ltS40_boxOk 24 ⟨397, 413, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_40 :
    ltS40_boxOk 24 ⟨413, 429, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_41 :
    ltS40_boxOk 24 ⟨429, 445, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_42 :
    ltS40_boxOk 24 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp24_43 :
    ltS40_boxOk 24 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      24 60 1 25 1 ltS40_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp24_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS40_sp26_0 :
    ltS40_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_1 :
    ltS40_boxOk 26 ⟨217, 218, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_2 :
    ltS40_boxOk 26 ⟨109, 110, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_3 :
    ltS40_boxOk 26 ⟨110, 111, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_4 :
    ltS40_boxOk 26 ⟨111, 112, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_5 :
    ltS40_boxOk 26 ⟨112, 113, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_6 :
    ltS40_boxOk 26 ⟨113, 114, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_7 :
    ltS40_boxOk 26 ⟨114, 115, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_8 :
    ltS40_boxOk 26 ⟨115, 116, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_9 :
    ltS40_boxOk 26 ⟨116, 117, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_10 :
    ltS40_boxOk 26 ⟨117, 118, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_11 :
    ltS40_boxOk 26 ⟨118, 119, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_12 :
    ltS40_boxOk 26 ⟨119, 121, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_13 :
    ltS40_boxOk 26 ⟨121, 123, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_14 :
    ltS40_boxOk 26 ⟨123, 125, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_15 :
    ltS40_boxOk 26 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_16 :
    ltS40_boxOk 26 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_17 :
    ltS40_boxOk 26 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_18 :
    ltS40_boxOk 26 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_19 :
    ltS40_boxOk 26 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_20 :
    ltS40_boxOk 26 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_21 :
    ltS40_boxOk 26 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_22 :
    ltS40_boxOk 26 ⟨139, 143, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_23 :
    ltS40_boxOk 26 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_24 :
    ltS40_boxOk 26 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_25 :
    ltS40_boxOk 26 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_26 :
    ltS40_boxOk 26 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_27 :
    ltS40_boxOk 26 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_28 :
    ltS40_boxOk 26 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_29 :
    ltS40_boxOk 26 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_30 :
    ltS40_boxOk 26 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_31 :
    ltS40_boxOk 26 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_32 :
    ltS40_boxOk 26 ⟨179, 187, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_33 :
    ltS40_boxOk 26 ⟨187, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_34 :
    ltS40_boxOk 26 ⟨195, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_35 :
    ltS40_boxOk 26 ⟨203, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_36 :
    ltS40_boxOk 26 ⟨211, 219, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_37 :
    ltS40_boxOk 26 ⟨219, 227, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_38 :
    ltS40_boxOk 26 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp26_39 :
    ltS40_boxOk 26 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      26 60 1 27 1 ltS40_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp26_39 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS40_sp28_0 :
    ltS40_boxOk 28 ⟨116, 117, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_1 :
    ltS40_boxOk 28 ⟨117, 118, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_2 :
    ltS40_boxOk 28 ⟨118, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_3 :
    ltS40_boxOk 28 ⟨119, 120, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_4 :
    ltS40_boxOk 28 ⟨120, 121, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_5 :
    ltS40_boxOk 28 ⟨121, 122, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_6 :
    ltS40_boxOk 28 ⟨122, 123, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_7 :
    ltS40_boxOk 28 ⟨123, 124, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_8 :
    ltS40_boxOk 28 ⟨124, 125, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_9 :
    ltS40_boxOk 28 ⟨125, 127, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_10 :
    ltS40_boxOk 28 ⟨127, 129, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_11 :
    ltS40_boxOk 28 ⟨129, 131, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_12 :
    ltS40_boxOk 28 ⟨131, 133, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_13 :
    ltS40_boxOk 28 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_14 :
    ltS40_boxOk 28 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_15 :
    ltS40_boxOk 28 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_16 :
    ltS40_boxOk 28 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_17 :
    ltS40_boxOk 28 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_18 :
    ltS40_boxOk 28 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_19 :
    ltS40_boxOk 28 ⟨145, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_20 :
    ltS40_boxOk 28 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_21 :
    ltS40_boxOk 28 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_22 :
    ltS40_boxOk 28 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_23 :
    ltS40_boxOk 28 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_24 :
    ltS40_boxOk 28 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_25 :
    ltS40_boxOk 28 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_26 :
    ltS40_boxOk 28 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_27 :
    ltS40_boxOk 28 ⟨177, 181, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_28 :
    ltS40_boxOk 28 ⟨181, 185, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_29 :
    ltS40_boxOk 28 ⟨185, 193, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_30 :
    ltS40_boxOk 28 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_31 :
    ltS40_boxOk 28 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_32 :
    ltS40_boxOk 28 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_33 :
    ltS40_boxOk 28 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_34 :
    ltS40_boxOk 28 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp28_35 :
    ltS40_boxOk 28 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      28 60 1 29 1 ltS40_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp28_35 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS40_sp30_0 :
    ltS40_boxOk 30 ⟨124, 125, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_1 :
    ltS40_boxOk 30 ⟨125, 126, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_2 :
    ltS40_boxOk 30 ⟨126, 127, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_3 :
    ltS40_boxOk 30 ⟨127, 128, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_4 :
    ltS40_boxOk 30 ⟨128, 129, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_5 :
    ltS40_boxOk 30 ⟨129, 130, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_6 :
    ltS40_boxOk 30 ⟨130, 131, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_7 :
    ltS40_boxOk 30 ⟨131, 132, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_8 :
    ltS40_boxOk 30 ⟨66, 67, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_9 :
    ltS40_boxOk 30 ⟨67, 68, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_10 :
    ltS40_boxOk 30 ⟨68, 69, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_11 :
    ltS40_boxOk 30 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_12 :
    ltS40_boxOk 30 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_13 :
    ltS40_boxOk 30 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_14 :
    ltS40_boxOk 30 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_15 :
    ltS40_boxOk 30 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_16 :
    ltS40_boxOk 30 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_17 :
    ltS40_boxOk 30 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_18 :
    ltS40_boxOk 30 ⟨38, 39, 1, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_19 :
    ltS40_boxOk 30 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_20 :
    ltS40_boxOk 30 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_21 :
    ltS40_boxOk 30 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_22 :
    ltS40_boxOk 30 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_23 :
    ltS40_boxOk 30 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_24 :
    ltS40_boxOk 30 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_25 :
    ltS40_boxOk 30 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_26 :
    ltS40_boxOk 30 ⟨46, 47, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_27 :
    ltS40_boxOk 30 ⟨47, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_28 :
    ltS40_boxOk 30 ⟨48, 50, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_29 :
    ltS40_boxOk 30 ⟨50, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_30 :
    ltS40_boxOk 30 ⟨52, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_31 :
    ltS40_boxOk 30 ⟨54, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_32 :
    ltS40_boxOk 30 ⟨56, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp30_33 :
    ltS40_boxOk 30 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      30 60 1 31 1 ltS40_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp30_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS40_sp32_0 :
    ltS40_boxOk 32 ⟨132, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_1 :
    ltS40_boxOk 32 ⟨133, 134, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_2 :
    ltS40_boxOk 32 ⟨134, 135, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_3 :
    ltS40_boxOk 32 ⟨135, 136, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_4 :
    ltS40_boxOk 32 ⟨136, 137, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_5 :
    ltS40_boxOk 32 ⟨137, 138, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_6 :
    ltS40_boxOk 32 ⟨69, 70, 2, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_7 :
    ltS40_boxOk 32 ⟨70, 71, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_8 :
    ltS40_boxOk 32 ⟨71, 72, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_9 :
    ltS40_boxOk 32 ⟨72, 73, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_10 :
    ltS40_boxOk 32 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_11 :
    ltS40_boxOk 32 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_12 :
    ltS40_boxOk 32 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_13 :
    ltS40_boxOk 32 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_14 :
    ltS40_boxOk 32 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_15 :
    ltS40_boxOk 32 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_16 :
    ltS40_boxOk 32 ⟨79, 81, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_17 :
    ltS40_boxOk 32 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_18 :
    ltS40_boxOk 32 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_19 :
    ltS40_boxOk 32 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_20 :
    ltS40_boxOk 32 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_21 :
    ltS40_boxOk 32 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_22 :
    ltS40_boxOk 32 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_23 :
    ltS40_boxOk 32 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_24 :
    ltS40_boxOk 32 ⟨95, 97, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_25 :
    ltS40_boxOk 32 ⟨97, 99, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_26 :
    ltS40_boxOk 32 ⟨99, 103, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_27 :
    ltS40_boxOk 32 ⟨103, 107, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_28 :
    ltS40_boxOk 32 ⟨107, 111, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_29 :
    ltS40_boxOk 32 ⟨111, 115, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp32_30 :
    ltS40_boxOk 32 ⟨115, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      32 60 1 33 1 ltS40_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp32_30 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS40_sp34_0 :
    ltS40_boxOk 34 ⟨140, 141, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_1 :
    ltS40_boxOk 34 ⟨141, 142, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_2 :
    ltS40_boxOk 34 ⟨142, 143, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_3 :
    ltS40_boxOk 34 ⟨143, 144, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_4 :
    ltS40_boxOk 34 ⟨144, 145, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_5 :
    ltS40_boxOk 34 ⟨145, 147, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_6 :
    ltS40_boxOk 34 ⟨147, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_7 :
    ltS40_boxOk 34 ⟨149, 151, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_8 :
    ltS40_boxOk 34 ⟨151, 153, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_9 :
    ltS40_boxOk 34 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_10 :
    ltS40_boxOk 34 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_11 :
    ltS40_boxOk 34 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_12 :
    ltS40_boxOk 34 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_13 :
    ltS40_boxOk 34 ⟨161, 163, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_14 :
    ltS40_boxOk 34 ⟨163, 167, 4, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_15 :
    ltS40_boxOk 34 ⟨167, 171, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_16 :
    ltS40_boxOk 34 ⟨171, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_17 :
    ltS40_boxOk 34 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_18 :
    ltS40_boxOk 34 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_19 :
    ltS40_boxOk 34 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_20 :
    ltS40_boxOk 34 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_21 :
    ltS40_boxOk 34 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_22 :
    ltS40_boxOk 34 ⟨195, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_23 :
    ltS40_boxOk 34 ⟨199, 203, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_24 :
    ltS40_boxOk 34 ⟨203, 211, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_25 :
    ltS40_boxOk 34 ⟨211, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_26 :
    ltS40_boxOk 34 ⟨219, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_27 :
    ltS40_boxOk 34 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS40_sp34_28 :
    ltS40_boxOk 34 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS40_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS40_m11 ltS40_m11Col ltS40_hsI
      34 60 1 35 1 ltS40_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS40_sp34_28 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
