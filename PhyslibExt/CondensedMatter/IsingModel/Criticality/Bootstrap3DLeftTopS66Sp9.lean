/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66Core

/-!
# Single Spin Chunk 9 for `[0.51680, 0.51700] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..36]` for `ltS66` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS66_sp26_0 :
    ltS66_boxOk 26 ⟨216, 217, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_1 :
    ltS66_boxOk 26 ⟨217, 218, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_2 :
    ltS66_boxOk 26 ⟨218, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_3 :
    ltS66_boxOk 26 ⟨219, 220, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_4 :
    ltS66_boxOk 26 ⟨220, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_5 :
    ltS66_boxOk 26 ⟨221, 222, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_6 :
    ltS66_boxOk 26 ⟨222, 223, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_7 :
    ltS66_boxOk 26 ⟨223, 224, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_8 :
    ltS66_boxOk 26 ⟨224, 225, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_9 :
    ltS66_boxOk 26 ⟨225, 227, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_10 :
    ltS66_boxOk 26 ⟨227, 229, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_11 :
    ltS66_boxOk 26 ⟨229, 231, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_12 :
    ltS66_boxOk 26 ⟨231, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_13 :
    ltS66_boxOk 26 ⟨233, 235, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_14 :
    ltS66_boxOk 26 ⟨235, 237, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_15 :
    ltS66_boxOk 26 ⟨237, 239, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_16 :
    ltS66_boxOk 26 ⟨239, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_17 :
    ltS66_boxOk 26 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_18 :
    ltS66_boxOk 26 ⟨243, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_19 :
    ltS66_boxOk 26 ⟨245, 247, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_20 :
    ltS66_boxOk 26 ⟨247, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_21 :
    ltS66_boxOk 26 ⟨249, 251, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_22 :
    ltS66_boxOk 26 ⟨251, 255, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_23 :
    ltS66_boxOk 26 ⟨255, 259, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_24 :
    ltS66_boxOk 26 ⟨259, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_25 :
    ltS66_boxOk 26 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_26 :
    ltS66_boxOk 26 ⟨267, 271, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_27 :
    ltS66_boxOk 26 ⟨271, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_28 :
    ltS66_boxOk 26 ⟨275, 279, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_29 :
    ltS66_boxOk 26 ⟨279, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_30 :
    ltS66_boxOk 26 ⟨283, 287, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_31 :
    ltS66_boxOk 26 ⟨287, 291, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_32 :
    ltS66_boxOk 26 ⟨291, 295, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_33 :
    ltS66_boxOk 26 ⟨295, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_34 :
    ltS66_boxOk 26 ⟨299, 307, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_35 :
    ltS66_boxOk 26 ⟨307, 315, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_36 :
    ltS66_boxOk 26 ⟨315, 323, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_37 :
    ltS66_boxOk 26 ⟨323, 331, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_38 :
    ltS66_boxOk 26 ⟨331, 339, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_39 :
    ltS66_boxOk 26 ⟨339, 347, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_40 :
    ltS66_boxOk 26 ⟨347, 355, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_41 :
    ltS66_boxOk 26 ⟨355, 363, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_42 :
    ltS66_boxOk 26 ⟨363, 371, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_43 :
    ltS66_boxOk 26 ⟨371, 379, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_44 :
    ltS66_boxOk 26 ⟨379, 387, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_45 :
    ltS66_boxOk 26 ⟨387, 395, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_46 :
    ltS66_boxOk 26 ⟨395, 411, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_47 :
    ltS66_boxOk 26 ⟨411, 427, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_48 :
    ltS66_boxOk 26 ⟨427, 443, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_49 :
    ltS66_boxOk 26 ⟨443, 459, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp26_50 :
    ltS66_boxOk 26 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      26 60 1 27 1 ltS66_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp26_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS66_sp28_0 :
    ltS66_boxOk 28 ⟨232, 233, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_1 :
    ltS66_boxOk 28 ⟨233, 234, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_2 :
    ltS66_boxOk 28 ⟨234, 235, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_3 :
    ltS66_boxOk 28 ⟨235, 236, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_4 :
    ltS66_boxOk 28 ⟨236, 237, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_5 :
    ltS66_boxOk 28 ⟨237, 238, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_6 :
    ltS66_boxOk 28 ⟨119, 120, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_7 :
    ltS66_boxOk 28 ⟨120, 121, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_8 :
    ltS66_boxOk 28 ⟨121, 122, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_9 :
    ltS66_boxOk 28 ⟨122, 123, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_10 :
    ltS66_boxOk 28 ⟨123, 124, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_11 :
    ltS66_boxOk 28 ⟨124, 125, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_12 :
    ltS66_boxOk 28 ⟨125, 126, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_13 :
    ltS66_boxOk 28 ⟨126, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_14 :
    ltS66_boxOk 28 ⟨127, 128, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_15 :
    ltS66_boxOk 28 ⟨128, 129, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_16 :
    ltS66_boxOk 28 ⟨129, 130, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_17 :
    ltS66_boxOk 28 ⟨130, 131, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_18 :
    ltS66_boxOk 28 ⟨131, 132, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_19 :
    ltS66_boxOk 28 ⟨66, 67, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_20 :
    ltS66_boxOk 28 ⟨67, 68, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_21 :
    ltS66_boxOk 28 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_22 :
    ltS66_boxOk 28 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_23 :
    ltS66_boxOk 28 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_24 :
    ltS66_boxOk 28 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_25 :
    ltS66_boxOk 28 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_26 :
    ltS66_boxOk 28 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_27 :
    ltS66_boxOk 28 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_28 :
    ltS66_boxOk 28 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_29 :
    ltS66_boxOk 28 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_30 :
    ltS66_boxOk 28 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_31 :
    ltS66_boxOk 28 ⟨39, 40, 1, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_32 :
    ltS66_boxOk 28 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_33 :
    ltS66_boxOk 28 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_34 :
    ltS66_boxOk 28 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_35 :
    ltS66_boxOk 28 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_36 :
    ltS66_boxOk 28 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_37 :
    ltS66_boxOk 28 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_38 :
    ltS66_boxOk 28 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_39 :
    ltS66_boxOk 28 ⟨47, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_40 :
    ltS66_boxOk 28 ⟨48, 49, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_41 :
    ltS66_boxOk 28 ⟨49, 50, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_42 :
    ltS66_boxOk 28 ⟨50, 51, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_43 :
    ltS66_boxOk 28 ⟨51, 53, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_44 :
    ltS66_boxOk 28 ⟨53, 55, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_45 :
    ltS66_boxOk 28 ⟨55, 57, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_46 :
    ltS66_boxOk 28 ⟨114, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp28_47 :
    ltS66_boxOk 28 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      28 60 1 29 1 ltS66_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp28_47 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS66_sp30_0 :
    ltS66_boxOk 30 ⟨248, 249, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_1 :
    ltS66_boxOk 30 ⟨249, 250, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_2 :
    ltS66_boxOk 30 ⟨250, 251, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_3 :
    ltS66_boxOk 30 ⟨251, 252, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_4 :
    ltS66_boxOk 30 ⟨126, 127, 4, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_5 :
    ltS66_boxOk 30 ⟨127, 128, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_6 :
    ltS66_boxOk 30 ⟨128, 129, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_7 :
    ltS66_boxOk 30 ⟨129, 130, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_8 :
    ltS66_boxOk 30 ⟨130, 131, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_9 :
    ltS66_boxOk 30 ⟨131, 132, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_10 :
    ltS66_boxOk 30 ⟨132, 133, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_11 :
    ltS66_boxOk 30 ⟨133, 134, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_12 :
    ltS66_boxOk 30 ⟨134, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_13 :
    ltS66_boxOk 30 ⟨135, 136, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_14 :
    ltS66_boxOk 30 ⟨136, 137, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_15 :
    ltS66_boxOk 30 ⟨137, 138, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_16 :
    ltS66_boxOk 30 ⟨69, 70, 2, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_17 :
    ltS66_boxOk 30 ⟨70, 71, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_18 :
    ltS66_boxOk 30 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_19 :
    ltS66_boxOk 30 ⟨72, 73, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_20 :
    ltS66_boxOk 30 ⟨73, 74, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_21 :
    ltS66_boxOk 30 ⟨74, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_22 :
    ltS66_boxOk 30 ⟨75, 76, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_23 :
    ltS66_boxOk 30 ⟨76, 77, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_24 :
    ltS66_boxOk 30 ⟨77, 78, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_25 :
    ltS66_boxOk 30 ⟨78, 79, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_26 :
    ltS66_boxOk 30 ⟨79, 80, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_27 :
    ltS66_boxOk 30 ⟨80, 81, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_28 :
    ltS66_boxOk 30 ⟨81, 83, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_29 :
    ltS66_boxOk 30 ⟨83, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_30 :
    ltS66_boxOk 30 ⟨85, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_31 :
    ltS66_boxOk 30 ⟨87, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_32 :
    ltS66_boxOk 30 ⟨89, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_33 :
    ltS66_boxOk 30 ⟨91, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_34 :
    ltS66_boxOk 30 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_35 :
    ltS66_boxOk 30 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_36 :
    ltS66_boxOk 30 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_37 :
    ltS66_boxOk 30 ⟨99, 101, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_38 :
    ltS66_boxOk 30 ⟨101, 103, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_39 :
    ltS66_boxOk 30 ⟨103, 105, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_40 :
    ltS66_boxOk 30 ⟨105, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_41 :
    ltS66_boxOk 30 ⟨109, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_42 :
    ltS66_boxOk 30 ⟨226, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp30_43 :
    ltS66_boxOk 30 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      30 60 1 31 1 ltS66_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp30_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS66_sp32_0 :
    ltS66_boxOk 32 ⟨264, 265, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_1 :
    ltS66_boxOk 32 ⟨265, 266, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_2 :
    ltS66_boxOk 32 ⟨133, 134, 4, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_3 :
    ltS66_boxOk 32 ⟨134, 135, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_4 :
    ltS66_boxOk 32 ⟨135, 136, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_5 :
    ltS66_boxOk 32 ⟨136, 137, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_6 :
    ltS66_boxOk 32 ⟨137, 138, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_7 :
    ltS66_boxOk 32 ⟨138, 139, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_8 :
    ltS66_boxOk 32 ⟨139, 140, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_9 :
    ltS66_boxOk 32 ⟨140, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_10 :
    ltS66_boxOk 32 ⟨141, 142, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_11 :
    ltS66_boxOk 32 ⟨142, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_12 :
    ltS66_boxOk 32 ⟨143, 144, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_13 :
    ltS66_boxOk 32 ⟨144, 145, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_14 :
    ltS66_boxOk 32 ⟨145, 147, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_15 :
    ltS66_boxOk 32 ⟨147, 149, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_16 :
    ltS66_boxOk 32 ⟨149, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_17 :
    ltS66_boxOk 32 ⟨151, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_18 :
    ltS66_boxOk 32 ⟨153, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_19 :
    ltS66_boxOk 32 ⟨155, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_20 :
    ltS66_boxOk 32 ⟨157, 159, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_21 :
    ltS66_boxOk 32 ⟨159, 161, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_22 :
    ltS66_boxOk 32 ⟨161, 163, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_23 :
    ltS66_boxOk 32 ⟨163, 165, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_24 :
    ltS66_boxOk 32 ⟨165, 167, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_25 :
    ltS66_boxOk 32 ⟨167, 169, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_26 :
    ltS66_boxOk 32 ⟨169, 173, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_27 :
    ltS66_boxOk 32 ⟨173, 177, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_28 :
    ltS66_boxOk 32 ⟨177, 181, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_29 :
    ltS66_boxOk 32 ⟨181, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_30 :
    ltS66_boxOk 32 ⟨185, 189, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_31 :
    ltS66_boxOk 32 ⟨189, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_32 :
    ltS66_boxOk 32 ⟨193, 197, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_33 :
    ltS66_boxOk 32 ⟨197, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_34 :
    ltS66_boxOk 32 ⟨201, 205, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_35 :
    ltS66_boxOk 32 ⟨205, 209, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_36 :
    ltS66_boxOk 32 ⟨209, 213, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_37 :
    ltS66_boxOk 32 ⟨213, 221, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_38 :
    ltS66_boxOk 32 ⟨221, 229, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_39 :
    ltS66_boxOk 32 ⟨458, 469, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp32_40 :
    ltS66_boxOk 32 ⟨469, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      32 60 1 33 1 ltS66_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp32_40 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS66_sp34_0 :
    ltS66_boxOk 34 ⟨280, 281, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_1 :
    ltS66_boxOk 34 ⟨281, 283, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_2 :
    ltS66_boxOk 34 ⟨283, 285, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_3 :
    ltS66_boxOk 34 ⟨285, 287, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_4 :
    ltS66_boxOk 34 ⟨287, 289, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_5 :
    ltS66_boxOk 34 ⟨289, 291, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_6 :
    ltS66_boxOk 34 ⟨291, 293, 8, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_7 :
    ltS66_boxOk 34 ⟨293, 295, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_8 :
    ltS66_boxOk 34 ⟨295, 297, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_9 :
    ltS66_boxOk 34 ⟨297, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_10 :
    ltS66_boxOk 34 ⟨299, 301, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_11 :
    ltS66_boxOk 34 ⟨301, 303, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_12 :
    ltS66_boxOk 34 ⟨303, 307, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_13 :
    ltS66_boxOk 34 ⟨307, 311, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_14 :
    ltS66_boxOk 34 ⟨311, 315, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_15 :
    ltS66_boxOk 34 ⟨315, 319, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_16 :
    ltS66_boxOk 34 ⟨319, 323, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_17 :
    ltS66_boxOk 34 ⟨323, 327, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_18 :
    ltS66_boxOk 34 ⟨327, 331, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_19 :
    ltS66_boxOk 34 ⟨331, 335, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_20 :
    ltS66_boxOk 34 ⟨335, 339, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_21 :
    ltS66_boxOk 34 ⟨339, 343, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_22 :
    ltS66_boxOk 34 ⟨343, 347, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_23 :
    ltS66_boxOk 34 ⟨347, 351, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_24 :
    ltS66_boxOk 34 ⟨351, 359, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_25 :
    ltS66_boxOk 34 ⟨359, 367, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_26 :
    ltS66_boxOk 34 ⟨367, 375, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_27 :
    ltS66_boxOk 34 ⟨375, 383, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_28 :
    ltS66_boxOk 34 ⟨383, 391, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_29 :
    ltS66_boxOk 34 ⟨391, 399, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_30 :
    ltS66_boxOk 34 ⟨399, 407, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_31 :
    ltS66_boxOk 34 ⟨407, 415, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_32 :
    ltS66_boxOk 34 ⟨415, 423, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_33 :
    ltS66_boxOk 34 ⟨423, 431, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_34 :
    ltS66_boxOk 34 ⟨431, 439, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_35 :
    ltS66_boxOk 34 ⟨439, 455, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_36 :
    ltS66_boxOk 34 ⟨910, 935, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp34_37 :
    ltS66_boxOk 34 ⟨935, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      34 60 1 35 1 ltS66_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp34_37 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS66_sp36_0 :
    ltS66_boxOk 36 ⟨148, 149, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_1 :
    ltS66_boxOk 36 ⟨149, 150, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_2 :
    ltS66_boxOk 36 ⟨150, 151, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_3 :
    ltS66_boxOk 36 ⟨151, 152, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_4 :
    ltS66_boxOk 36 ⟨152, 153, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_5 :
    ltS66_boxOk 36 ⟨153, 154, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_6 :
    ltS66_boxOk 36 ⟨154, 155, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_7 :
    ltS66_boxOk 36 ⟨155, 156, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_8 :
    ltS66_boxOk 36 ⟨156, 157, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_9 :
    ltS66_boxOk 36 ⟨157, 158, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_10 :
    ltS66_boxOk 36 ⟨79, 80, 2, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_11 :
    ltS66_boxOk 36 ⟨80, 81, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_12 :
    ltS66_boxOk 36 ⟨81, 82, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_13 :
    ltS66_boxOk 36 ⟨82, 83, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_14 :
    ltS66_boxOk 36 ⟨83, 84, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_15 :
    ltS66_boxOk 36 ⟨84, 85, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_16 :
    ltS66_boxOk 36 ⟨85, 86, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_17 :
    ltS66_boxOk 36 ⟨86, 87, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_18 :
    ltS66_boxOk 36 ⟨87, 88, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_19 :
    ltS66_boxOk 36 ⟨88, 89, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_20 :
    ltS66_boxOk 36 ⟨89, 90, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_21 :
    ltS66_boxOk 36 ⟨90, 91, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_22 :
    ltS66_boxOk 36 ⟨91, 93, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_23 :
    ltS66_boxOk 36 ⟨93, 95, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_24 :
    ltS66_boxOk 36 ⟨95, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_25 :
    ltS66_boxOk 36 ⟨97, 99, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_26 :
    ltS66_boxOk 36 ⟨99, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_27 :
    ltS66_boxOk 36 ⟨101, 103, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_28 :
    ltS66_boxOk 36 ⟨103, 105, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_29 :
    ltS66_boxOk 36 ⟨105, 107, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_30 :
    ltS66_boxOk 36 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_31 :
    ltS66_boxOk 36 ⟨109, 111, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_32 :
    ltS66_boxOk 36 ⟨111, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_33 :
    ltS66_boxOk 36 ⟨113, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS66_sp36_34 :
    ltS66_boxOk 36 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS66_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS66_m11 ltS66_m11Col ltS66_hsI
      36 60 1 37 1 ltS66_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS66_sp36_34 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
