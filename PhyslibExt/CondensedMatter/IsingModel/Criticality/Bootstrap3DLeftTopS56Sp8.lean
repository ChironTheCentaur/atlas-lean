/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 8 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..40]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp26_0 :
    ltS56_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_1 :
    ltS56_boxOk 26 ⟨217, 218, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_2 :
    ltS56_boxOk 26 ⟨218, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_3 :
    ltS56_boxOk 26 ⟨219, 220, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_4 :
    ltS56_boxOk 26 ⟨220, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_5 :
    ltS56_boxOk 26 ⟨221, 223, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_6 :
    ltS56_boxOk 26 ⟨223, 225, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_7 :
    ltS56_boxOk 26 ⟨225, 227, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_8 :
    ltS56_boxOk 26 ⟨227, 229, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_9 :
    ltS56_boxOk 26 ⟨229, 231, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_10 :
    ltS56_boxOk 26 ⟨231, 233, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_11 :
    ltS56_boxOk 26 ⟨233, 235, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_12 :
    ltS56_boxOk 26 ⟨235, 237, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_13 :
    ltS56_boxOk 26 ⟨237, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_14 :
    ltS56_boxOk 26 ⟨239, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_15 :
    ltS56_boxOk 26 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_16 :
    ltS56_boxOk 26 ⟨243, 247, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_17 :
    ltS56_boxOk 26 ⟨247, 251, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_18 :
    ltS56_boxOk 26 ⟨251, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_19 :
    ltS56_boxOk 26 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_20 :
    ltS56_boxOk 26 ⟨259, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_21 :
    ltS56_boxOk 26 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_22 :
    ltS56_boxOk 26 ⟨267, 271, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_23 :
    ltS56_boxOk 26 ⟨271, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_24 :
    ltS56_boxOk 26 ⟨275, 279, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_25 :
    ltS56_boxOk 26 ⟨279, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_26 :
    ltS56_boxOk 26 ⟨283, 291, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_27 :
    ltS56_boxOk 26 ⟨291, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_28 :
    ltS56_boxOk 26 ⟨299, 307, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_29 :
    ltS56_boxOk 26 ⟨307, 315, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_30 :
    ltS56_boxOk 26 ⟨315, 323, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_31 :
    ltS56_boxOk 26 ⟨323, 331, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_32 :
    ltS56_boxOk 26 ⟨331, 339, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_33 :
    ltS56_boxOk 26 ⟨339, 347, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_34 :
    ltS56_boxOk 26 ⟨347, 355, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_35 :
    ltS56_boxOk 26 ⟨355, 363, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_36 :
    ltS56_boxOk 26 ⟨363, 379, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_37 :
    ltS56_boxOk 26 ⟨379, 395, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_38 :
    ltS56_boxOk 26 ⟨395, 411, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_39 :
    ltS56_boxOk 26 ⟨411, 427, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_40 :
    ltS56_boxOk 26 ⟨427, 443, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_41 :
    ltS56_boxOk 26 ⟨443, 459, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp26_42 :
    ltS56_boxOk 26 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      26 60 1 27 1 ltS56_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp26_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp28_0 :
    ltS56_boxOk 28 ⟨232, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_1 :
    ltS56_boxOk 28 ⟨233, 234, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_2 :
    ltS56_boxOk 28 ⟨234, 235, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_3 :
    ltS56_boxOk 28 ⟨235, 237, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_4 :
    ltS56_boxOk 28 ⟨237, 239, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_5 :
    ltS56_boxOk 28 ⟨239, 241, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_6 :
    ltS56_boxOk 28 ⟨241, 243, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_7 :
    ltS56_boxOk 28 ⟨243, 245, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_8 :
    ltS56_boxOk 28 ⟨245, 247, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_9 :
    ltS56_boxOk 28 ⟨247, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_10 :
    ltS56_boxOk 28 ⟨249, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_11 :
    ltS56_boxOk 28 ⟨251, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_12 :
    ltS56_boxOk 28 ⟨253, 255, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_13 :
    ltS56_boxOk 28 ⟨255, 259, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_14 :
    ltS56_boxOk 28 ⟨259, 263, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_15 :
    ltS56_boxOk 28 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_16 :
    ltS56_boxOk 28 ⟨267, 271, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_17 :
    ltS56_boxOk 28 ⟨271, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_18 :
    ltS56_boxOk 28 ⟨275, 279, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_19 :
    ltS56_boxOk 28 ⟨279, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_20 :
    ltS56_boxOk 28 ⟨283, 287, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_21 :
    ltS56_boxOk 28 ⟨287, 291, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_22 :
    ltS56_boxOk 28 ⟨291, 295, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_23 :
    ltS56_boxOk 28 ⟨295, 303, 8, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_24 :
    ltS56_boxOk 28 ⟨303, 311, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_25 :
    ltS56_boxOk 28 ⟨311, 319, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_26 :
    ltS56_boxOk 28 ⟨319, 327, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_27 :
    ltS56_boxOk 28 ⟨327, 335, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_28 :
    ltS56_boxOk 28 ⟨335, 343, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_29 :
    ltS56_boxOk 28 ⟨343, 351, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_30 :
    ltS56_boxOk 28 ⟨351, 359, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_31 :
    ltS56_boxOk 28 ⟨359, 367, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_32 :
    ltS56_boxOk 28 ⟨367, 375, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_33 :
    ltS56_boxOk 28 ⟨375, 391, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_34 :
    ltS56_boxOk 28 ⟨391, 407, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_35 :
    ltS56_boxOk 28 ⟨407, 423, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_36 :
    ltS56_boxOk 28 ⟨423, 439, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_37 :
    ltS56_boxOk 28 ⟨439, 455, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp28_38 :
    ltS56_boxOk 28 ⟨455, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      28 60 1 29 1 ltS56_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp28_38 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp30_0 :
    ltS56_boxOk 30 ⟨248, 249, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_1 :
    ltS56_boxOk 30 ⟨249, 251, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_2 :
    ltS56_boxOk 30 ⟨251, 253, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_3 :
    ltS56_boxOk 30 ⟨253, 255, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_4 :
    ltS56_boxOk 30 ⟨255, 257, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_5 :
    ltS56_boxOk 30 ⟨257, 259, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_6 :
    ltS56_boxOk 30 ⟨259, 261, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_7 :
    ltS56_boxOk 30 ⟨261, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_8 :
    ltS56_boxOk 30 ⟨263, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_9 :
    ltS56_boxOk 30 ⟨265, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_10 :
    ltS56_boxOk 30 ⟨267, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_11 :
    ltS56_boxOk 30 ⟨269, 273, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_12 :
    ltS56_boxOk 30 ⟨273, 277, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_13 :
    ltS56_boxOk 30 ⟨277, 281, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_14 :
    ltS56_boxOk 30 ⟨281, 285, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_15 :
    ltS56_boxOk 30 ⟨285, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_16 :
    ltS56_boxOk 30 ⟨289, 293, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_17 :
    ltS56_boxOk 30 ⟨293, 297, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_18 :
    ltS56_boxOk 30 ⟨297, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_19 :
    ltS56_boxOk 30 ⟨301, 305, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_20 :
    ltS56_boxOk 30 ⟨305, 309, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_21 :
    ltS56_boxOk 30 ⟨309, 317, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_22 :
    ltS56_boxOk 30 ⟨317, 325, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_23 :
    ltS56_boxOk 30 ⟨325, 333, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_24 :
    ltS56_boxOk 30 ⟨333, 341, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_25 :
    ltS56_boxOk 30 ⟨341, 349, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_26 :
    ltS56_boxOk 30 ⟨349, 357, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_27 :
    ltS56_boxOk 30 ⟨357, 365, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_28 :
    ltS56_boxOk 30 ⟨365, 373, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_29 :
    ltS56_boxOk 30 ⟨373, 381, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_30 :
    ltS56_boxOk 30 ⟨381, 389, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_31 :
    ltS56_boxOk 30 ⟨389, 405, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_32 :
    ltS56_boxOk 30 ⟨405, 421, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_33 :
    ltS56_boxOk 30 ⟨421, 437, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_34 :
    ltS56_boxOk 30 ⟨437, 453, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_35 :
    ltS56_boxOk 30 ⟨906, 933, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp30_36 :
    ltS56_boxOk 30 ⟨933, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      30 60 1 31 1 ltS56_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp30_36 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp32_0 :
    ltS56_boxOk 32 ⟨132, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_1 :
    ltS56_boxOk 32 ⟨133, 134, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_2 :
    ltS56_boxOk 32 ⟨134, 135, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_3 :
    ltS56_boxOk 32 ⟨135, 136, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_4 :
    ltS56_boxOk 32 ⟨136, 137, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_5 :
    ltS56_boxOk 32 ⟨137, 138, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_6 :
    ltS56_boxOk 32 ⟨138, 139, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_7 :
    ltS56_boxOk 32 ⟨139, 140, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_8 :
    ltS56_boxOk 32 ⟨140, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_9 :
    ltS56_boxOk 32 ⟨141, 143, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_10 :
    ltS56_boxOk 32 ⟨143, 145, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_11 :
    ltS56_boxOk 32 ⟨145, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_12 :
    ltS56_boxOk 32 ⟨147, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_13 :
    ltS56_boxOk 32 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_14 :
    ltS56_boxOk 32 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_15 :
    ltS56_boxOk 32 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_16 :
    ltS56_boxOk 32 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_17 :
    ltS56_boxOk 32 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_18 :
    ltS56_boxOk 32 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_19 :
    ltS56_boxOk 32 ⟨161, 165, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_20 :
    ltS56_boxOk 32 ⟨165, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_21 :
    ltS56_boxOk 32 ⟨169, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_22 :
    ltS56_boxOk 32 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_23 :
    ltS56_boxOk 32 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_24 :
    ltS56_boxOk 32 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_25 :
    ltS56_boxOk 32 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_26 :
    ltS56_boxOk 32 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_27 :
    ltS56_boxOk 32 ⟨193, 197, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_28 :
    ltS56_boxOk 32 ⟨197, 201, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_29 :
    ltS56_boxOk 32 ⟨201, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_30 :
    ltS56_boxOk 32 ⟨209, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_31 :
    ltS56_boxOk 32 ⟨217, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_32 :
    ltS56_boxOk 32 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp32_33 :
    ltS56_boxOk 32 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      32 60 1 33 1 ltS56_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp32_33 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp34_0 :
    ltS56_boxOk 34 ⟨140, 141, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_1 :
    ltS56_boxOk 34 ⟨141, 142, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_2 :
    ltS56_boxOk 34 ⟨142, 143, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_3 :
    ltS56_boxOk 34 ⟨143, 144, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_4 :
    ltS56_boxOk 34 ⟨144, 145, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_5 :
    ltS56_boxOk 34 ⟨145, 146, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_6 :
    ltS56_boxOk 34 ⟨146, 147, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_7 :
    ltS56_boxOk 34 ⟨147, 148, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_8 :
    ltS56_boxOk 34 ⟨74, 75, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_9 :
    ltS56_boxOk 34 ⟨75, 76, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_10 :
    ltS56_boxOk 34 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_11 :
    ltS56_boxOk 34 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_12 :
    ltS56_boxOk 34 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_13 :
    ltS56_boxOk 34 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_14 :
    ltS56_boxOk 34 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_15 :
    ltS56_boxOk 34 ⟨81, 82, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_16 :
    ltS56_boxOk 34 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_17 :
    ltS56_boxOk 34 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_18 :
    ltS56_boxOk 34 ⟨42, 43, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_19 :
    ltS56_boxOk 34 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_20 :
    ltS56_boxOk 34 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_21 :
    ltS56_boxOk 34 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_22 :
    ltS56_boxOk 34 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_23 :
    ltS56_boxOk 34 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_24 :
    ltS56_boxOk 34 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_25 :
    ltS56_boxOk 34 ⟨49, 50, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_26 :
    ltS56_boxOk 34 ⟨50, 51, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_27 :
    ltS56_boxOk 34 ⟨51, 53, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_28 :
    ltS56_boxOk 34 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_29 :
    ltS56_boxOk 34 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_30 :
    ltS56_boxOk 34 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp34_31 :
    ltS56_boxOk 34 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      34 60 1 35 1 ltS56_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp34_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp36_0 :
    ltS56_boxOk 36 ⟨148, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_1 :
    ltS56_boxOk 36 ⟨149, 150, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_2 :
    ltS56_boxOk 36 ⟨150, 151, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_3 :
    ltS56_boxOk 36 ⟨151, 152, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_4 :
    ltS56_boxOk 36 ⟨152, 153, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_5 :
    ltS56_boxOk 36 ⟨153, 154, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_6 :
    ltS56_boxOk 36 ⟨77, 78, 2, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_7 :
    ltS56_boxOk 36 ⟨78, 79, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_8 :
    ltS56_boxOk 36 ⟨79, 80, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_9 :
    ltS56_boxOk 36 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_10 :
    ltS56_boxOk 36 ⟨81, 82, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_11 :
    ltS56_boxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_12 :
    ltS56_boxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_13 :
    ltS56_boxOk 36 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_14 :
    ltS56_boxOk 36 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_15 :
    ltS56_boxOk 36 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_16 :
    ltS56_boxOk 36 ⟨87, 89, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_17 :
    ltS56_boxOk 36 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_18 :
    ltS56_boxOk 36 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_19 :
    ltS56_boxOk 36 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_20 :
    ltS56_boxOk 36 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_21 :
    ltS56_boxOk 36 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_22 :
    ltS56_boxOk 36 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_23 :
    ltS56_boxOk 36 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_24 :
    ltS56_boxOk 36 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_25 :
    ltS56_boxOk 36 ⟨105, 109, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_26 :
    ltS56_boxOk 36 ⟨109, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_27 :
    ltS56_boxOk 36 ⟨226, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp36_28 :
    ltS56_boxOk 36 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      36 60 1 37 1 ltS56_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp36_28 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp38_0 :
    ltS56_boxOk 38 ⟨156, 157, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_1 :
    ltS56_boxOk 38 ⟨157, 158, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_2 :
    ltS56_boxOk 38 ⟨158, 159, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_3 :
    ltS56_boxOk 38 ⟨159, 160, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_4 :
    ltS56_boxOk 38 ⟨160, 161, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_5 :
    ltS56_boxOk 38 ⟨161, 163, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_6 :
    ltS56_boxOk 38 ⟨163, 165, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_7 :
    ltS56_boxOk 38 ⟨165, 167, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_8 :
    ltS56_boxOk 38 ⟨167, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_9 :
    ltS56_boxOk 38 ⟨169, 171, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_10 :
    ltS56_boxOk 38 ⟨171, 173, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_11 :
    ltS56_boxOk 38 ⟨173, 175, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_12 :
    ltS56_boxOk 38 ⟨175, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_13 :
    ltS56_boxOk 38 ⟨177, 179, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_14 :
    ltS56_boxOk 38 ⟨179, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_15 :
    ltS56_boxOk 38 ⟨181, 185, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_16 :
    ltS56_boxOk 38 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_17 :
    ltS56_boxOk 38 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_18 :
    ltS56_boxOk 38 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_19 :
    ltS56_boxOk 38 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_20 :
    ltS56_boxOk 38 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_21 :
    ltS56_boxOk 38 ⟨205, 209, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_22 :
    ltS56_boxOk 38 ⟨209, 213, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_23 :
    ltS56_boxOk 38 ⟨213, 217, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_24 :
    ltS56_boxOk 38 ⟨217, 225, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_25 :
    ltS56_boxOk 38 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp38_26 :
    ltS56_boxOk 38 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      38 60 1 39 1 ltS56_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp38_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp40_0 :
    ltS56_boxOk 40 ⟨164, 165, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_1 :
    ltS56_boxOk 40 ⟨165, 166, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_2 :
    ltS56_boxOk 40 ⟨166, 167, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_3 :
    ltS56_boxOk 40 ⟨167, 168, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_4 :
    ltS56_boxOk 40 ⟨84, 85, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_5 :
    ltS56_boxOk 40 ⟨85, 86, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_6 :
    ltS56_boxOk 40 ⟨86, 87, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_7 :
    ltS56_boxOk 40 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_8 :
    ltS56_boxOk 40 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_9 :
    ltS56_boxOk 40 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_10 :
    ltS56_boxOk 40 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_11 :
    ltS56_boxOk 40 ⟨91, 92, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_12 :
    ltS56_boxOk 40 ⟨92, 93, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_13 :
    ltS56_boxOk 40 ⟨93, 95, 2, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_14 :
    ltS56_boxOk 40 ⟨95, 97, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_15 :
    ltS56_boxOk 40 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_16 :
    ltS56_boxOk 40 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_17 :
    ltS56_boxOk 40 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_18 :
    ltS56_boxOk 40 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_19 :
    ltS56_boxOk 40 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_20 :
    ltS56_boxOk 40 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_21 :
    ltS56_boxOk 40 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_22 :
    ltS56_boxOk 40 ⟨111, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_23 :
    ltS56_boxOk 40 ⟨113, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp40_24 :
    ltS56_boxOk 40 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      40 60 1 41 1 ltS56_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp40_24 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
