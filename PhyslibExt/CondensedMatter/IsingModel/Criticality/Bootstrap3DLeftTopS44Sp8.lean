/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core

/-!
# Single Spin Chunk 8 for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..48]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp26_0 :
    ltS44_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_1 :
    ltS44_boxOk 26 ⟨217, 218, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_2 :
    ltS44_boxOk 26 ⟨109, 110, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_3 :
    ltS44_boxOk 26 ⟨110, 111, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_4 :
    ltS44_boxOk 26 ⟨111, 112, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_5 :
    ltS44_boxOk 26 ⟨112, 113, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_6 :
    ltS44_boxOk 26 ⟨113, 114, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_7 :
    ltS44_boxOk 26 ⟨114, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_8 :
    ltS44_boxOk 26 ⟨115, 116, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_9 :
    ltS44_boxOk 26 ⟨116, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_10 :
    ltS44_boxOk 26 ⟨117, 118, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_11 :
    ltS44_boxOk 26 ⟨118, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_12 :
    ltS44_boxOk 26 ⟨119, 121, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_13 :
    ltS44_boxOk 26 ⟨121, 123, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_14 :
    ltS44_boxOk 26 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_15 :
    ltS44_boxOk 26 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_16 :
    ltS44_boxOk 26 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_17 :
    ltS44_boxOk 26 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_18 :
    ltS44_boxOk 26 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_19 :
    ltS44_boxOk 26 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_20 :
    ltS44_boxOk 26 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_21 :
    ltS44_boxOk 26 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_22 :
    ltS44_boxOk 26 ⟨139, 143, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_23 :
    ltS44_boxOk 26 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_24 :
    ltS44_boxOk 26 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_25 :
    ltS44_boxOk 26 ⟨151, 155, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_26 :
    ltS44_boxOk 26 ⟨155, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_27 :
    ltS44_boxOk 26 ⟨159, 163, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_28 :
    ltS44_boxOk 26 ⟨163, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_29 :
    ltS44_boxOk 26 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_30 :
    ltS44_boxOk 26 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_31 :
    ltS44_boxOk 26 ⟨175, 179, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_32 :
    ltS44_boxOk 26 ⟨179, 187, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_33 :
    ltS44_boxOk 26 ⟨187, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_34 :
    ltS44_boxOk 26 ⟨195, 203, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_35 :
    ltS44_boxOk 26 ⟨203, 211, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_36 :
    ltS44_boxOk 26 ⟨211, 219, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_37 :
    ltS44_boxOk 26 ⟨219, 227, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_38 :
    ltS44_boxOk 26 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp26_39 :
    ltS44_boxOk 26 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      26 60 1 27 1 ltS44_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp26_39 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp28_0 :
    ltS44_boxOk 28 ⟨116, 117, 4, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_1 :
    ltS44_boxOk 28 ⟨117, 118, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_2 :
    ltS44_boxOk 28 ⟨118, 119, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_3 :
    ltS44_boxOk 28 ⟨119, 120, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_4 :
    ltS44_boxOk 28 ⟨120, 121, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_5 :
    ltS44_boxOk 28 ⟨121, 122, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_6 :
    ltS44_boxOk 28 ⟨122, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_7 :
    ltS44_boxOk 28 ⟨123, 124, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_8 :
    ltS44_boxOk 28 ⟨124, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_9 :
    ltS44_boxOk 28 ⟨125, 127, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_10 :
    ltS44_boxOk 28 ⟨127, 129, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_11 :
    ltS44_boxOk 28 ⟨129, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_12 :
    ltS44_boxOk 28 ⟨131, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_13 :
    ltS44_boxOk 28 ⟨133, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_14 :
    ltS44_boxOk 28 ⟨135, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_15 :
    ltS44_boxOk 28 ⟨137, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_16 :
    ltS44_boxOk 28 ⟨139, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_17 :
    ltS44_boxOk 28 ⟨141, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_18 :
    ltS44_boxOk 28 ⟨143, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_19 :
    ltS44_boxOk 28 ⟨145, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_20 :
    ltS44_boxOk 28 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_21 :
    ltS44_boxOk 28 ⟨153, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_22 :
    ltS44_boxOk 28 ⟨157, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_23 :
    ltS44_boxOk 28 ⟨161, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_24 :
    ltS44_boxOk 28 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_25 :
    ltS44_boxOk 28 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_26 :
    ltS44_boxOk 28 ⟨173, 177, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_27 :
    ltS44_boxOk 28 ⟨177, 181, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_28 :
    ltS44_boxOk 28 ⟨181, 185, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_29 :
    ltS44_boxOk 28 ⟨185, 193, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_30 :
    ltS44_boxOk 28 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_31 :
    ltS44_boxOk 28 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_32 :
    ltS44_boxOk 28 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_33 :
    ltS44_boxOk 28 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_34 :
    ltS44_boxOk 28 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp28_35 :
    ltS44_boxOk 28 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      28 60 1 29 1 ltS44_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp28_35 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp30_0 :
    ltS44_boxOk 30 ⟨124, 125, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_1 :
    ltS44_boxOk 30 ⟨125, 126, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_2 :
    ltS44_boxOk 30 ⟨126, 127, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_3 :
    ltS44_boxOk 30 ⟨127, 128, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_4 :
    ltS44_boxOk 30 ⟨128, 129, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_5 :
    ltS44_boxOk 30 ⟨129, 130, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_6 :
    ltS44_boxOk 30 ⟨130, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_7 :
    ltS44_boxOk 30 ⟨131, 132, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_8 :
    ltS44_boxOk 30 ⟨66, 67, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_9 :
    ltS44_boxOk 30 ⟨67, 68, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_10 :
    ltS44_boxOk 30 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_11 :
    ltS44_boxOk 30 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_12 :
    ltS44_boxOk 30 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_13 :
    ltS44_boxOk 30 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_14 :
    ltS44_boxOk 30 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_15 :
    ltS44_boxOk 30 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_16 :
    ltS44_boxOk 30 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_17 :
    ltS44_boxOk 30 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_18 :
    ltS44_boxOk 30 ⟨38, 39, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_19 :
    ltS44_boxOk 30 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_20 :
    ltS44_boxOk 30 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_21 :
    ltS44_boxOk 30 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_22 :
    ltS44_boxOk 30 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_23 :
    ltS44_boxOk 30 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_24 :
    ltS44_boxOk 30 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_25 :
    ltS44_boxOk 30 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_26 :
    ltS44_boxOk 30 ⟨46, 47, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_27 :
    ltS44_boxOk 30 ⟨47, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_28 :
    ltS44_boxOk 30 ⟨48, 50, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_29 :
    ltS44_boxOk 30 ⟨50, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_30 :
    ltS44_boxOk 30 ⟨52, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_31 :
    ltS44_boxOk 30 ⟨54, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_32 :
    ltS44_boxOk 30 ⟨56, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp30_33 :
    ltS44_boxOk 30 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      30 60 1 31 1 ltS44_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp30_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp32_0 :
    ltS44_boxOk 32 ⟨132, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_1 :
    ltS44_boxOk 32 ⟨133, 134, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_2 :
    ltS44_boxOk 32 ⟨134, 135, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_3 :
    ltS44_boxOk 32 ⟨135, 136, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_4 :
    ltS44_boxOk 32 ⟨136, 137, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_5 :
    ltS44_boxOk 32 ⟨137, 138, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_6 :
    ltS44_boxOk 32 ⟨69, 70, 2, 13, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_7 :
    ltS44_boxOk 32 ⟨70, 71, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_8 :
    ltS44_boxOk 32 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_9 :
    ltS44_boxOk 32 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_10 :
    ltS44_boxOk 32 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_11 :
    ltS44_boxOk 32 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_12 :
    ltS44_boxOk 32 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_13 :
    ltS44_boxOk 32 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_14 :
    ltS44_boxOk 32 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_15 :
    ltS44_boxOk 32 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_16 :
    ltS44_boxOk 32 ⟨79, 81, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_17 :
    ltS44_boxOk 32 ⟨81, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_18 :
    ltS44_boxOk 32 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_19 :
    ltS44_boxOk 32 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_20 :
    ltS44_boxOk 32 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_21 :
    ltS44_boxOk 32 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_22 :
    ltS44_boxOk 32 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_23 :
    ltS44_boxOk 32 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_24 :
    ltS44_boxOk 32 ⟨95, 97, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_25 :
    ltS44_boxOk 32 ⟨97, 99, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_26 :
    ltS44_boxOk 32 ⟨99, 103, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_27 :
    ltS44_boxOk 32 ⟨103, 107, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_28 :
    ltS44_boxOk 32 ⟨107, 111, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_29 :
    ltS44_boxOk 32 ⟨111, 115, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp32_30 :
    ltS44_boxOk 32 ⟨115, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      32 60 1 33 1 ltS44_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp32_30 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp34_0 :
    ltS44_boxOk 34 ⟨140, 141, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_1 :
    ltS44_boxOk 34 ⟨141, 142, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_2 :
    ltS44_boxOk 34 ⟨142, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_3 :
    ltS44_boxOk 34 ⟨143, 144, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_4 :
    ltS44_boxOk 34 ⟨144, 145, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_5 :
    ltS44_boxOk 34 ⟨145, 147, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_6 :
    ltS44_boxOk 34 ⟨147, 149, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_7 :
    ltS44_boxOk 34 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_8 :
    ltS44_boxOk 34 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_9 :
    ltS44_boxOk 34 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_10 :
    ltS44_boxOk 34 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_11 :
    ltS44_boxOk 34 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_12 :
    ltS44_boxOk 34 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_13 :
    ltS44_boxOk 34 ⟨161, 163, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_14 :
    ltS44_boxOk 34 ⟨163, 167, 4, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_15 :
    ltS44_boxOk 34 ⟨167, 171, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_16 :
    ltS44_boxOk 34 ⟨171, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_17 :
    ltS44_boxOk 34 ⟨175, 179, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_18 :
    ltS44_boxOk 34 ⟨179, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_19 :
    ltS44_boxOk 34 ⟨183, 187, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_20 :
    ltS44_boxOk 34 ⟨187, 191, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_21 :
    ltS44_boxOk 34 ⟨191, 195, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_22 :
    ltS44_boxOk 34 ⟨195, 199, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_23 :
    ltS44_boxOk 34 ⟨199, 203, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_24 :
    ltS44_boxOk 34 ⟨203, 211, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_25 :
    ltS44_boxOk 34 ⟨211, 219, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_26 :
    ltS44_boxOk 34 ⟨219, 227, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_27 :
    ltS44_boxOk 34 ⟨454, 467, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp34_28 :
    ltS44_boxOk 34 ⟨467, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      34 60 1 35 1 ltS44_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp34_28 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp36_0 :
    ltS44_boxOk 36 ⟨148, 149, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_1 :
    ltS44_boxOk 36 ⟨149, 150, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_2 :
    ltS44_boxOk 36 ⟨150, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_3 :
    ltS44_boxOk 36 ⟨151, 152, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_4 :
    ltS44_boxOk 36 ⟨76, 77, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_5 :
    ltS44_boxOk 36 ⟨77, 78, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_6 :
    ltS44_boxOk 36 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_7 :
    ltS44_boxOk 36 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_8 :
    ltS44_boxOk 36 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_9 :
    ltS44_boxOk 36 ⟨81, 82, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_10 :
    ltS44_boxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_11 :
    ltS44_boxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_12 :
    ltS44_boxOk 36 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_13 :
    ltS44_boxOk 36 ⟨85, 87, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_14 :
    ltS44_boxOk 36 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_15 :
    ltS44_boxOk 36 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_16 :
    ltS44_boxOk 36 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_17 :
    ltS44_boxOk 36 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_18 :
    ltS44_boxOk 36 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_19 :
    ltS44_boxOk 36 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_20 :
    ltS44_boxOk 36 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_21 :
    ltS44_boxOk 36 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_22 :
    ltS44_boxOk 36 ⟨103, 105, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_23 :
    ltS44_boxOk 36 ⟨105, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_24 :
    ltS44_boxOk 36 ⟨109, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_25 :
    ltS44_boxOk 36 ⟨226, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp36_26 :
    ltS44_boxOk 36 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      36 60 1 37 1 ltS44_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp36_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp38_0 :
    ltS44_boxOk 38 ⟨156, 157, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_1 :
    ltS44_boxOk 38 ⟨157, 158, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_2 :
    ltS44_boxOk 38 ⟨158, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_3 :
    ltS44_boxOk 38 ⟨159, 161, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_4 :
    ltS44_boxOk 38 ⟨161, 163, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_5 :
    ltS44_boxOk 38 ⟨163, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_6 :
    ltS44_boxOk 38 ⟨165, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_7 :
    ltS44_boxOk 38 ⟨167, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_8 :
    ltS44_boxOk 38 ⟨169, 171, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_9 :
    ltS44_boxOk 38 ⟨171, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_10 :
    ltS44_boxOk 38 ⟨173, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_11 :
    ltS44_boxOk 38 ⟨175, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_12 :
    ltS44_boxOk 38 ⟨177, 181, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_13 :
    ltS44_boxOk 38 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_14 :
    ltS44_boxOk 38 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_15 :
    ltS44_boxOk 38 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_16 :
    ltS44_boxOk 38 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_17 :
    ltS44_boxOk 38 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_18 :
    ltS44_boxOk 38 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_19 :
    ltS44_boxOk 38 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_20 :
    ltS44_boxOk 38 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_21 :
    ltS44_boxOk 38 ⟨213, 217, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_22 :
    ltS44_boxOk 38 ⟨217, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_23 :
    ltS44_boxOk 38 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp38_24 :
    ltS44_boxOk 38 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      38 60 1 39 1 ltS44_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp38_24 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp40_0 :
    ltS44_boxOk 40 ⟨164, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_1 :
    ltS44_boxOk 40 ⟨165, 166, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_2 :
    ltS44_boxOk 40 ⟨83, 84, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_3 :
    ltS44_boxOk 40 ⟨84, 85, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_4 :
    ltS44_boxOk 40 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_5 :
    ltS44_boxOk 40 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_6 :
    ltS44_boxOk 40 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_7 :
    ltS44_boxOk 40 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_8 :
    ltS44_boxOk 40 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_9 :
    ltS44_boxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_10 :
    ltS44_boxOk 40 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_11 :
    ltS44_boxOk 40 ⟨46, 47, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_12 :
    ltS44_boxOk 40 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_13 :
    ltS44_boxOk 40 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_14 :
    ltS44_boxOk 40 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_15 :
    ltS44_boxOk 40 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_16 :
    ltS44_boxOk 40 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_17 :
    ltS44_boxOk 40 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_18 :
    ltS44_boxOk 40 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_19 :
    ltS44_boxOk 40 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_20 :
    ltS44_boxOk 40 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_21 :
    ltS44_boxOk 40 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp40_22 :
    ltS44_boxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      40 60 1 41 1 ltS44_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp40_22 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp42_0 :
    ltS44_boxOk 42 ⟨172, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_1 :
    ltS44_boxOk 42 ⟨173, 175, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_2 :
    ltS44_boxOk 42 ⟨175, 177, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_3 :
    ltS44_boxOk 42 ⟨177, 179, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_4 :
    ltS44_boxOk 42 ⟨179, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_5 :
    ltS44_boxOk 42 ⟨181, 183, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_6 :
    ltS44_boxOk 42 ⟨183, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_7 :
    ltS44_boxOk 42 ⟨185, 187, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_8 :
    ltS44_boxOk 42 ⟨187, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_9 :
    ltS44_boxOk 42 ⟨189, 193, 4, 7, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_10 :
    ltS44_boxOk 42 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_11 :
    ltS44_boxOk 42 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_12 :
    ltS44_boxOk 42 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_13 :
    ltS44_boxOk 42 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_14 :
    ltS44_boxOk 42 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_15 :
    ltS44_boxOk 42 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_16 :
    ltS44_boxOk 42 ⟨217, 221, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_17 :
    ltS44_boxOk 42 ⟨221, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_18 :
    ltS44_boxOk 42 ⟨225, 229, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_19 :
    ltS44_boxOk 42 ⟨229, 237, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp42_20 :
    ltS44_boxOk 42 ⟨237, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      42 60 1 43 1 ltS44_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp42_20 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp44_0 :
    ltS44_boxOk 44 ⟨90, 91, 2, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_1 :
    ltS44_boxOk 44 ⟨91, 92, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_2 :
    ltS44_boxOk 44 ⟨92, 93, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_3 :
    ltS44_boxOk 44 ⟨93, 94, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_4 :
    ltS44_boxOk 44 ⟨94, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_5 :
    ltS44_boxOk 44 ⟨95, 96, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_6 :
    ltS44_boxOk 44 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_7 :
    ltS44_boxOk 44 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_8 :
    ltS44_boxOk 44 ⟨49, 50, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_9 :
    ltS44_boxOk 44 ⟨50, 51, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_10 :
    ltS44_boxOk 44 ⟨51, 52, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_11 :
    ltS44_boxOk 44 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_12 :
    ltS44_boxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_13 :
    ltS44_boxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_14 :
    ltS44_boxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_15 :
    ltS44_boxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_16 :
    ltS44_boxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_17 :
    ltS44_boxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp44_18 :
    ltS44_boxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      44 60 1 45 1 ltS44_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp44_18 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp46_0 :
    ltS44_boxOk 46 ⟨94, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_1 :
    ltS44_boxOk 46 ⟨95, 96, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_2 :
    ltS44_boxOk 46 ⟨96, 97, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_3 :
    ltS44_boxOk 46 ⟨97, 98, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_4 :
    ltS44_boxOk 46 ⟨98, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_5 :
    ltS44_boxOk 46 ⟨99, 100, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_6 :
    ltS44_boxOk 46 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_7 :
    ltS44_boxOk 46 ⟨101, 103, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_8 :
    ltS44_boxOk 46 ⟨103, 105, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_9 :
    ltS44_boxOk 46 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_10 :
    ltS44_boxOk 46 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_11 :
    ltS44_boxOk 46 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_12 :
    ltS44_boxOk 46 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_13 :
    ltS44_boxOk 46 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_14 :
    ltS44_boxOk 46 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp46_15 :
    ltS44_boxOk 46 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      46 60 1 47 1 ltS44_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp46_15 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS44_sp48_0 :
    ltS44_boxOk 48 ⟨98, 99, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_1 :
    ltS44_boxOk 48 ⟨99, 100, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_2 :
    ltS44_boxOk 48 ⟨100, 101, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_3 :
    ltS44_boxOk 48 ⟨101, 102, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_4 :
    ltS44_boxOk 48 ⟨102, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_5 :
    ltS44_boxOk 48 ⟨103, 104, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_6 :
    ltS44_boxOk 48 ⟨104, 105, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_7 :
    ltS44_boxOk 48 ⟨105, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_8 :
    ltS44_boxOk 48 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_9 :
    ltS44_boxOk 48 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_10 :
    ltS44_boxOk 48 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_11 :
    ltS44_boxOk 48 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_12 :
    ltS44_boxOk 48 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp48_13 :
    ltS44_boxOk 48 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS44_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      48 60 1 49 1 ltS44_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp48_13 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
