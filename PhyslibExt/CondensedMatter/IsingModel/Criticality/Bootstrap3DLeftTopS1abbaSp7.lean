/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 7 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..28]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp18_0 :
    ltS1abba_boxOk 18 ⟨304, 305, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_1 :
    ltS1abba_boxOk 18 ⟨305, 306, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_2 :
    ltS1abba_boxOk 18 ⟨306, 307, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_3 :
    ltS1abba_boxOk 18 ⟨307, 308, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_4 :
    ltS1abba_boxOk 18 ⟨308, 309, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_5 :
    ltS1abba_boxOk 18 ⟨309, 310, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_6 :
    ltS1abba_boxOk 18 ⟨155, 156, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_7 :
    ltS1abba_boxOk 18 ⟨156, 157, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_8 :
    ltS1abba_boxOk 18 ⟨157, 158, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_9 :
    ltS1abba_boxOk 18 ⟨158, 159, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_10 :
    ltS1abba_boxOk 18 ⟨159, 160, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_11 :
    ltS1abba_boxOk 18 ⟨160, 161, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_12 :
    ltS1abba_boxOk 18 ⟨161, 162, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_13 :
    ltS1abba_boxOk 18 ⟨162, 163, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_14 :
    ltS1abba_boxOk 18 ⟨163, 164, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_15 :
    ltS1abba_boxOk 18 ⟨164, 165, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_16 :
    ltS1abba_boxOk 18 ⟨165, 166, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_17 :
    ltS1abba_boxOk 18 ⟨166, 167, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_18 :
    ltS1abba_boxOk 18 ⟨167, 169, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_19 :
    ltS1abba_boxOk 18 ⟨169, 171, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_20 :
    ltS1abba_boxOk 18 ⟨171, 173, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_21 :
    ltS1abba_boxOk 18 ⟨173, 175, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_22 :
    ltS1abba_boxOk 18 ⟨175, 177, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_23 :
    ltS1abba_boxOk 18 ⟨177, 179, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_24 :
    ltS1abba_boxOk 18 ⟨179, 181, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_25 :
    ltS1abba_boxOk 18 ⟨181, 183, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_26 :
    ltS1abba_boxOk 18 ⟨183, 185, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_27 :
    ltS1abba_boxOk 18 ⟨185, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_28 :
    ltS1abba_boxOk 18 ⟨187, 189, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_29 :
    ltS1abba_boxOk 18 ⟨189, 191, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_30 :
    ltS1abba_boxOk 18 ⟨191, 195, 8, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_31 :
    ltS1abba_boxOk 18 ⟨195, 199, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_32 :
    ltS1abba_boxOk 18 ⟨199, 203, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_33 :
    ltS1abba_boxOk 18 ⟨203, 207, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_34 :
    ltS1abba_boxOk 18 ⟨207, 211, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_35 :
    ltS1abba_boxOk 18 ⟨211, 215, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_36 :
    ltS1abba_boxOk 18 ⟨215, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_37 :
    ltS1abba_boxOk 18 ⟨219, 223, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_38 :
    ltS1abba_boxOk 18 ⟨223, 227, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_39 :
    ltS1abba_boxOk 18 ⟨227, 231, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_40 :
    ltS1abba_boxOk 18 ⟨231, 239, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_41 :
    ltS1abba_boxOk 18 ⟨239, 247, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_42 :
    ltS1abba_boxOk 18 ⟨247, 255, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_43 :
    ltS1abba_boxOk 18 ⟨255, 263, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_44 :
    ltS1abba_boxOk 18 ⟨263, 271, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_45 :
    ltS1abba_boxOk 18 ⟨271, 279, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_46 :
    ltS1abba_boxOk 18 ⟨279, 287, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_47 :
    ltS1abba_boxOk 18 ⟨287, 295, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_48 :
    ltS1abba_boxOk 18 ⟨295, 303, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_49 :
    ltS1abba_boxOk 18 ⟨303, 319, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp18_50 :
    ltS1abba_boxOk 18 ⟨319, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      18 40 1 19 1 ltS1abba_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp18_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp20_0 :
    ltS1abba_boxOk 20 ⟨168, 169, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_1 :
    ltS1abba_boxOk 20 ⟨169, 170, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_2 :
    ltS1abba_boxOk 20 ⟨170, 171, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_3 :
    ltS1abba_boxOk 20 ⟨171, 172, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_4 :
    ltS1abba_boxOk 20 ⟨172, 173, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_5 :
    ltS1abba_boxOk 20 ⟨173, 174, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_6 :
    ltS1abba_boxOk 20 ⟨174, 175, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_7 :
    ltS1abba_boxOk 20 ⟨175, 176, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_8 :
    ltS1abba_boxOk 20 ⟨176, 177, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_9 :
    ltS1abba_boxOk 20 ⟨177, 178, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_10 :
    ltS1abba_boxOk 20 ⟨178, 179, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_11 :
    ltS1abba_boxOk 20 ⟨179, 181, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_12 :
    ltS1abba_boxOk 20 ⟨181, 183, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_13 :
    ltS1abba_boxOk 20 ⟨183, 185, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_14 :
    ltS1abba_boxOk 20 ⟨185, 187, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_15 :
    ltS1abba_boxOk 20 ⟨187, 189, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_16 :
    ltS1abba_boxOk 20 ⟨189, 191, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_17 :
    ltS1abba_boxOk 20 ⟨191, 193, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_18 :
    ltS1abba_boxOk 20 ⟨193, 195, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_19 :
    ltS1abba_boxOk 20 ⟨195, 197, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_20 :
    ltS1abba_boxOk 20 ⟨197, 199, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_21 :
    ltS1abba_boxOk 20 ⟨199, 201, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_22 :
    ltS1abba_boxOk 20 ⟨201, 203, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_23 :
    ltS1abba_boxOk 20 ⟨203, 207, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_24 :
    ltS1abba_boxOk 20 ⟨207, 211, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_25 :
    ltS1abba_boxOk 20 ⟨211, 215, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_26 :
    ltS1abba_boxOk 20 ⟨215, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_27 :
    ltS1abba_boxOk 20 ⟨219, 223, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_28 :
    ltS1abba_boxOk 20 ⟨223, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_29 :
    ltS1abba_boxOk 20 ⟨227, 231, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_30 :
    ltS1abba_boxOk 20 ⟨231, 235, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_31 :
    ltS1abba_boxOk 20 ⟨235, 239, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_32 :
    ltS1abba_boxOk 20 ⟨239, 243, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_33 :
    ltS1abba_boxOk 20 ⟨243, 251, 8, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_34 :
    ltS1abba_boxOk 20 ⟨251, 259, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_35 :
    ltS1abba_boxOk 20 ⟨259, 267, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_36 :
    ltS1abba_boxOk 20 ⟨267, 275, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_37 :
    ltS1abba_boxOk 20 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_38 :
    ltS1abba_boxOk 20 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_39 :
    ltS1abba_boxOk 20 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_40 :
    ltS1abba_boxOk 20 ⟨299, 307, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp20_41 :
    ltS1abba_boxOk 20 ⟨307, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      20 40 1 21 1 ltS1abba_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp20_41 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp22_0 :
    ltS1abba_boxOk 22 ⟨184, 185, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_1 :
    ltS1abba_boxOk 22 ⟨185, 186, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_2 :
    ltS1abba_boxOk 22 ⟨186, 187, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_3 :
    ltS1abba_boxOk 22 ⟨187, 188, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_4 :
    ltS1abba_boxOk 22 ⟨188, 189, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_5 :
    ltS1abba_boxOk 22 ⟨189, 190, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_6 :
    ltS1abba_boxOk 22 ⟨190, 191, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_7 :
    ltS1abba_boxOk 22 ⟨191, 192, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_8 :
    ltS1abba_boxOk 22 ⟨96, 97, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_9 :
    ltS1abba_boxOk 22 ⟨97, 98, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_10 :
    ltS1abba_boxOk 22 ⟨98, 99, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_11 :
    ltS1abba_boxOk 22 ⟨99, 100, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_12 :
    ltS1abba_boxOk 22 ⟨100, 101, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_13 :
    ltS1abba_boxOk 22 ⟨101, 102, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_14 :
    ltS1abba_boxOk 22 ⟨102, 103, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_15 :
    ltS1abba_boxOk 22 ⟨103, 104, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_16 :
    ltS1abba_boxOk 22 ⟨104, 105, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_17 :
    ltS1abba_boxOk 22 ⟨105, 106, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_18 :
    ltS1abba_boxOk 22 ⟨106, 107, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_19 :
    ltS1abba_boxOk 22 ⟨107, 109, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_20 :
    ltS1abba_boxOk 22 ⟨109, 111, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_21 :
    ltS1abba_boxOk 22 ⟨111, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_22 :
    ltS1abba_boxOk 22 ⟨113, 115, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_23 :
    ltS1abba_boxOk 22 ⟨115, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_24 :
    ltS1abba_boxOk 22 ⟨117, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_25 :
    ltS1abba_boxOk 22 ⟨119, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_26 :
    ltS1abba_boxOk 22 ⟨121, 123, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_27 :
    ltS1abba_boxOk 22 ⟨123, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_28 :
    ltS1abba_boxOk 22 ⟨125, 127, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_29 :
    ltS1abba_boxOk 22 ⟨127, 131, 4, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_30 :
    ltS1abba_boxOk 22 ⟨131, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_31 :
    ltS1abba_boxOk 22 ⟨135, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_32 :
    ltS1abba_boxOk 22 ⟨139, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_33 :
    ltS1abba_boxOk 22 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_34 :
    ltS1abba_boxOk 22 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_35 :
    ltS1abba_boxOk 22 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp22_36 :
    ltS1abba_boxOk 22 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      22 40 1 23 1 ltS1abba_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp22_36 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp24_0 :
    ltS1abba_boxOk 24 ⟨200, 201, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_1 :
    ltS1abba_boxOk 24 ⟨201, 202, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_2 :
    ltS1abba_boxOk 24 ⟨202, 203, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_3 :
    ltS1abba_boxOk 24 ⟨203, 204, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_4 :
    ltS1abba_boxOk 24 ⟨204, 205, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_5 :
    ltS1abba_boxOk 24 ⟨205, 207, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_6 :
    ltS1abba_boxOk 24 ⟨207, 209, 8, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_7 :
    ltS1abba_boxOk 24 ⟨209, 211, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_8 :
    ltS1abba_boxOk 24 ⟨211, 213, 8, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_9 :
    ltS1abba_boxOk 24 ⟨213, 215, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_10 :
    ltS1abba_boxOk 24 ⟨215, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_11 :
    ltS1abba_boxOk 24 ⟨217, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_12 :
    ltS1abba_boxOk 24 ⟨219, 221, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_13 :
    ltS1abba_boxOk 24 ⟨221, 223, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_14 :
    ltS1abba_boxOk 24 ⟨223, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_15 :
    ltS1abba_boxOk 24 ⟨225, 229, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_16 :
    ltS1abba_boxOk 24 ⟨229, 233, 8, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_17 :
    ltS1abba_boxOk 24 ⟨233, 237, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_18 :
    ltS1abba_boxOk 24 ⟨237, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_19 :
    ltS1abba_boxOk 24 ⟨241, 245, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_20 :
    ltS1abba_boxOk 24 ⟨245, 249, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_21 :
    ltS1abba_boxOk 24 ⟨249, 253, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_22 :
    ltS1abba_boxOk 24 ⟨253, 257, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_23 :
    ltS1abba_boxOk 24 ⟨257, 261, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_24 :
    ltS1abba_boxOk 24 ⟨261, 265, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_25 :
    ltS1abba_boxOk 24 ⟨265, 273, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_26 :
    ltS1abba_boxOk 24 ⟨273, 281, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_27 :
    ltS1abba_boxOk 24 ⟨281, 289, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_28 :
    ltS1abba_boxOk 24 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_29 :
    ltS1abba_boxOk 24 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_30 :
    ltS1abba_boxOk 24 ⟨610, 625, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp24_31 :
    ltS1abba_boxOk 24 ⟨625, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      24 40 1 25 1 ltS1abba_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp24_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp26_0 :
    ltS1abba_boxOk 26 ⟨216, 217, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_1 :
    ltS1abba_boxOk 26 ⟨217, 218, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_2 :
    ltS1abba_boxOk 26 ⟨109, 110, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_3 :
    ltS1abba_boxOk 26 ⟨110, 111, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_4 :
    ltS1abba_boxOk 26 ⟨111, 112, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_5 :
    ltS1abba_boxOk 26 ⟨112, 113, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_6 :
    ltS1abba_boxOk 26 ⟨113, 114, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_7 :
    ltS1abba_boxOk 26 ⟨114, 115, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_8 :
    ltS1abba_boxOk 26 ⟨115, 116, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_9 :
    ltS1abba_boxOk 26 ⟨116, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_10 :
    ltS1abba_boxOk 26 ⟨117, 118, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_11 :
    ltS1abba_boxOk 26 ⟨118, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_12 :
    ltS1abba_boxOk 26 ⟨119, 121, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_13 :
    ltS1abba_boxOk 26 ⟨121, 123, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_14 :
    ltS1abba_boxOk 26 ⟨123, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_15 :
    ltS1abba_boxOk 26 ⟨125, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_16 :
    ltS1abba_boxOk 26 ⟨127, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_17 :
    ltS1abba_boxOk 26 ⟨129, 131, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_18 :
    ltS1abba_boxOk 26 ⟨131, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_19 :
    ltS1abba_boxOk 26 ⟨133, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_20 :
    ltS1abba_boxOk 26 ⟨135, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_21 :
    ltS1abba_boxOk 26 ⟨137, 139, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_22 :
    ltS1abba_boxOk 26 ⟨139, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_23 :
    ltS1abba_boxOk 26 ⟨143, 147, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_24 :
    ltS1abba_boxOk 26 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_25 :
    ltS1abba_boxOk 26 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp26_26 :
    ltS1abba_boxOk 26 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      26 40 1 27 1 ltS1abba_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp26_26 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp28_0 :
    ltS1abba_boxOk 28 ⟨116, 117, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_1 :
    ltS1abba_boxOk 28 ⟨117, 118, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_2 :
    ltS1abba_boxOk 28 ⟨118, 119, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_3 :
    ltS1abba_boxOk 28 ⟨119, 120, 4, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_4 :
    ltS1abba_boxOk 28 ⟨120, 121, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_5 :
    ltS1abba_boxOk 28 ⟨121, 122, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_6 :
    ltS1abba_boxOk 28 ⟨122, 123, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_7 :
    ltS1abba_boxOk 28 ⟨123, 124, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_8 :
    ltS1abba_boxOk 28 ⟨124, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_9 :
    ltS1abba_boxOk 28 ⟨125, 127, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_10 :
    ltS1abba_boxOk 28 ⟨127, 129, 4, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_11 :
    ltS1abba_boxOk 28 ⟨129, 131, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_12 :
    ltS1abba_boxOk 28 ⟨131, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_13 :
    ltS1abba_boxOk 28 ⟨133, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_14 :
    ltS1abba_boxOk 28 ⟨135, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_15 :
    ltS1abba_boxOk 28 ⟨137, 139, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_16 :
    ltS1abba_boxOk 28 ⟨139, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_17 :
    ltS1abba_boxOk 28 ⟨141, 143, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_18 :
    ltS1abba_boxOk 28 ⟨143, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_19 :
    ltS1abba_boxOk 28 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_20 :
    ltS1abba_boxOk 28 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_21 :
    ltS1abba_boxOk 28 ⟨306, 313, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp28_22 :
    ltS1abba_boxOk 28 ⟨313, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      28 40 1 29 1 ltS1abba_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp28_22 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
