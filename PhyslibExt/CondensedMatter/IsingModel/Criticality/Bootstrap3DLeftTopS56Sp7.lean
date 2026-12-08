/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 7 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..24]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp18_0 :
    ltS56_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_1 :
    ltS56_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_2 :
    ltS56_boxOk 18 ⟨306, 307, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_3 :
    ltS56_boxOk 18 ⟨307, 308, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_4 :
    ltS56_boxOk 18 ⟨308, 309, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_5 :
    ltS56_boxOk 18 ⟨309, 310, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_6 :
    ltS56_boxOk 18 ⟨310, 311, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_7 :
    ltS56_boxOk 18 ⟨311, 312, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_8 :
    ltS56_boxOk 18 ⟨156, 157, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_9 :
    ltS56_boxOk 18 ⟨157, 158, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_10 :
    ltS56_boxOk 18 ⟨158, 159, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_11 :
    ltS56_boxOk 18 ⟨159, 160, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_12 :
    ltS56_boxOk 18 ⟨160, 161, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_13 :
    ltS56_boxOk 18 ⟨161, 162, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_14 :
    ltS56_boxOk 18 ⟨162, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_15 :
    ltS56_boxOk 18 ⟨163, 164, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_16 :
    ltS56_boxOk 18 ⟨164, 165, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_17 :
    ltS56_boxOk 18 ⟨165, 166, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_18 :
    ltS56_boxOk 18 ⟨166, 167, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_19 :
    ltS56_boxOk 18 ⟨167, 168, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_20 :
    ltS56_boxOk 18 ⟨168, 169, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_21 :
    ltS56_boxOk 18 ⟨169, 171, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_22 :
    ltS56_boxOk 18 ⟨171, 173, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_23 :
    ltS56_boxOk 18 ⟨173, 175, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_24 :
    ltS56_boxOk 18 ⟨175, 177, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_25 :
    ltS56_boxOk 18 ⟨177, 179, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_26 :
    ltS56_boxOk 18 ⟨179, 181, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_27 :
    ltS56_boxOk 18 ⟨181, 183, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_28 :
    ltS56_boxOk 18 ⟨183, 185, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_29 :
    ltS56_boxOk 18 ⟨185, 187, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_30 :
    ltS56_boxOk 18 ⟨187, 189, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_31 :
    ltS56_boxOk 18 ⟨189, 191, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_32 :
    ltS56_boxOk 18 ⟨191, 193, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_33 :
    ltS56_boxOk 18 ⟨193, 197, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_34 :
    ltS56_boxOk 18 ⟨197, 201, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_35 :
    ltS56_boxOk 18 ⟨201, 205, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_36 :
    ltS56_boxOk 18 ⟨205, 209, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_37 :
    ltS56_boxOk 18 ⟨209, 213, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_38 :
    ltS56_boxOk 18 ⟨213, 217, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_39 :
    ltS56_boxOk 18 ⟨217, 221, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_40 :
    ltS56_boxOk 18 ⟨221, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_41 :
    ltS56_boxOk 18 ⟨225, 229, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_42 :
    ltS56_boxOk 18 ⟨229, 233, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_43 :
    ltS56_boxOk 18 ⟨233, 237, 8, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_44 :
    ltS56_boxOk 18 ⟨237, 245, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_45 :
    ltS56_boxOk 18 ⟨245, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_46 :
    ltS56_boxOk 18 ⟨253, 261, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_47 :
    ltS56_boxOk 18 ⟨261, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_48 :
    ltS56_boxOk 18 ⟨269, 277, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_49 :
    ltS56_boxOk 18 ⟨277, 285, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_50 :
    ltS56_boxOk 18 ⟨285, 293, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_51 :
    ltS56_boxOk 18 ⟨293, 301, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_52 :
    ltS56_boxOk 18 ⟨301, 309, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_53 :
    ltS56_boxOk 18 ⟨309, 317, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_54 :
    ltS56_boxOk 18 ⟨317, 333, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_55 :
    ltS56_boxOk 18 ⟨333, 349, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_56 :
    ltS56_boxOk 18 ⟨349, 365, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_57 :
    ltS56_boxOk 18 ⟨365, 381, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_58 :
    ltS56_boxOk 18 ⟨381, 397, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_59 :
    ltS56_boxOk 18 ⟨397, 413, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_60 :
    ltS56_boxOk 18 ⟨413, 429, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_61 :
    ltS56_boxOk 18 ⟨429, 445, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_62 :
    ltS56_boxOk 18 ⟨445, 461, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp18_63 :
    ltS56_boxOk 18 ⟨461, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      18 60 1 19 1 ltS56_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp18_63 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp20_0 :
    ltS56_boxOk 20 ⟨336, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_1 :
    ltS56_boxOk 20 ⟨337, 338, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_2 :
    ltS56_boxOk 20 ⟨338, 339, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_3 :
    ltS56_boxOk 20 ⟨339, 341, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_4 :
    ltS56_boxOk 20 ⟨341, 343, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_5 :
    ltS56_boxOk 20 ⟨343, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_6 :
    ltS56_boxOk 20 ⟨345, 347, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_7 :
    ltS56_boxOk 20 ⟨347, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_8 :
    ltS56_boxOk 20 ⟨349, 351, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_9 :
    ltS56_boxOk 20 ⟨351, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_10 :
    ltS56_boxOk 20 ⟨353, 355, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_11 :
    ltS56_boxOk 20 ⟨355, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_12 :
    ltS56_boxOk 20 ⟨357, 359, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_13 :
    ltS56_boxOk 20 ⟨359, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_14 :
    ltS56_boxOk 20 ⟨361, 363, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_15 :
    ltS56_boxOk 20 ⟨363, 367, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_16 :
    ltS56_boxOk 20 ⟨367, 371, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_17 :
    ltS56_boxOk 20 ⟨371, 375, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_18 :
    ltS56_boxOk 20 ⟨375, 379, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_19 :
    ltS56_boxOk 20 ⟨379, 383, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_20 :
    ltS56_boxOk 20 ⟨383, 387, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_21 :
    ltS56_boxOk 20 ⟨387, 391, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_22 :
    ltS56_boxOk 20 ⟨391, 395, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_23 :
    ltS56_boxOk 20 ⟨395, 399, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_24 :
    ltS56_boxOk 20 ⟨399, 403, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_25 :
    ltS56_boxOk 20 ⟨403, 407, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_26 :
    ltS56_boxOk 20 ⟨407, 411, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_27 :
    ltS56_boxOk 20 ⟨411, 419, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_28 :
    ltS56_boxOk 20 ⟨419, 427, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_29 :
    ltS56_boxOk 20 ⟨427, 435, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_30 :
    ltS56_boxOk 20 ⟨435, 443, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_31 :
    ltS56_boxOk 20 ⟨443, 451, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_32 :
    ltS56_boxOk 20 ⟨451, 459, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_33 :
    ltS56_boxOk 20 ⟨459, 467, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_34 :
    ltS56_boxOk 20 ⟨467, 475, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_35 :
    ltS56_boxOk 20 ⟨475, 483, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_36 :
    ltS56_boxOk 20 ⟨483, 491, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_37 :
    ltS56_boxOk 20 ⟨491, 499, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_38 :
    ltS56_boxOk 20 ⟨499, 515, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_39 :
    ltS56_boxOk 20 ⟨515, 531, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_40 :
    ltS56_boxOk 20 ⟨531, 547, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_41 :
    ltS56_boxOk 20 ⟨547, 563, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_42 :
    ltS56_boxOk 20 ⟨563, 579, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_43 :
    ltS56_boxOk 20 ⟨579, 595, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_44 :
    ltS56_boxOk 20 ⟨595, 611, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_45 :
    ltS56_boxOk 20 ⟨611, 627, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_46 :
    ltS56_boxOk 20 ⟨627, 643, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_47 :
    ltS56_boxOk 20 ⟨643, 659, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_48 :
    ltS56_boxOk 20 ⟨659, 691, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_49 :
    ltS56_boxOk 20 ⟨691, 723, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_50 :
    ltS56_boxOk 20 ⟨723, 755, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_51 :
    ltS56_boxOk 20 ⟨755, 787, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_52 :
    ltS56_boxOk 20 ⟨787, 819, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_53 :
    ltS56_boxOk 20 ⟨819, 851, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_54 :
    ltS56_boxOk 20 ⟨851, 883, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_55 :
    ltS56_boxOk 20 ⟨883, 915, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp20_56 :
    ltS56_boxOk 20 ⟨915, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      20 60 1 21 1 ltS56_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp20_56 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp22_0 :
    ltS56_boxOk 22 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_1 :
    ltS56_boxOk 22 ⟨185, 186, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_2 :
    ltS56_boxOk 22 ⟨186, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_3 :
    ltS56_boxOk 22 ⟨187, 188, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_4 :
    ltS56_boxOk 22 ⟨188, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_5 :
    ltS56_boxOk 22 ⟨189, 190, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_6 :
    ltS56_boxOk 22 ⟨190, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_7 :
    ltS56_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_8 :
    ltS56_boxOk 22 ⟨192, 193, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_9 :
    ltS56_boxOk 22 ⟨193, 194, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_10 :
    ltS56_boxOk 22 ⟨97, 98, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_11 :
    ltS56_boxOk 22 ⟨98, 99, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_12 :
    ltS56_boxOk 22 ⟨99, 100, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_13 :
    ltS56_boxOk 22 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_14 :
    ltS56_boxOk 22 ⟨101, 102, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_15 :
    ltS56_boxOk 22 ⟨102, 103, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_16 :
    ltS56_boxOk 22 ⟨103, 104, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_17 :
    ltS56_boxOk 22 ⟨104, 105, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_18 :
    ltS56_boxOk 22 ⟨105, 106, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_19 :
    ltS56_boxOk 22 ⟨106, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_20 :
    ltS56_boxOk 22 ⟨107, 108, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_21 :
    ltS56_boxOk 22 ⟨108, 109, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_22 :
    ltS56_boxOk 22 ⟨109, 111, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_23 :
    ltS56_boxOk 22 ⟨111, 113, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_24 :
    ltS56_boxOk 22 ⟨113, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_25 :
    ltS56_boxOk 22 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_26 :
    ltS56_boxOk 22 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_27 :
    ltS56_boxOk 22 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_28 :
    ltS56_boxOk 22 ⟨121, 123, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_29 :
    ltS56_boxOk 22 ⟨123, 125, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_30 :
    ltS56_boxOk 22 ⟨125, 127, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_31 :
    ltS56_boxOk 22 ⟨127, 129, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_32 :
    ltS56_boxOk 22 ⟨129, 133, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_33 :
    ltS56_boxOk 22 ⟨133, 137, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_34 :
    ltS56_boxOk 22 ⟨137, 141, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_35 :
    ltS56_boxOk 22 ⟨141, 145, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_36 :
    ltS56_boxOk 22 ⟨145, 149, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_37 :
    ltS56_boxOk 22 ⟨149, 153, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_38 :
    ltS56_boxOk 22 ⟨153, 157, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_39 :
    ltS56_boxOk 22 ⟨157, 161, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_40 :
    ltS56_boxOk 22 ⟨161, 165, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_41 :
    ltS56_boxOk 22 ⟨165, 169, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_42 :
    ltS56_boxOk 22 ⟨169, 177, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_43 :
    ltS56_boxOk 22 ⟨177, 185, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_44 :
    ltS56_boxOk 22 ⟨185, 193, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_45 :
    ltS56_boxOk 22 ⟨193, 201, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_46 :
    ltS56_boxOk 22 ⟨201, 209, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_47 :
    ltS56_boxOk 22 ⟨209, 217, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_48 :
    ltS56_boxOk 22 ⟨217, 225, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_49 :
    ltS56_boxOk 22 ⟨450, 465, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp22_50 :
    ltS56_boxOk 22 ⟨465, 480, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      22 60 1 23 1 ltS56_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp22_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS56_sp24_0 :
    ltS56_boxOk 24 ⟨200, 201, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_1 :
    ltS56_boxOk 24 ⟨201, 202, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_2 :
    ltS56_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_3 :
    ltS56_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_4 :
    ltS56_boxOk 24 ⟨204, 205, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_5 :
    ltS56_boxOk 24 ⟨205, 206, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_6 :
    ltS56_boxOk 24 ⟨206, 207, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_7 :
    ltS56_boxOk 24 ⟨207, 209, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_8 :
    ltS56_boxOk 24 ⟨209, 211, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_9 :
    ltS56_boxOk 24 ⟨211, 213, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_10 :
    ltS56_boxOk 24 ⟨213, 215, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_11 :
    ltS56_boxOk 24 ⟨215, 217, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_12 :
    ltS56_boxOk 24 ⟨217, 219, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_13 :
    ltS56_boxOk 24 ⟨219, 221, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_14 :
    ltS56_boxOk 24 ⟨221, 223, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_15 :
    ltS56_boxOk 24 ⟨223, 225, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_16 :
    ltS56_boxOk 24 ⟨225, 227, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_17 :
    ltS56_boxOk 24 ⟨227, 229, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_18 :
    ltS56_boxOk 24 ⟨229, 233, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_19 :
    ltS56_boxOk 24 ⟨233, 237, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_20 :
    ltS56_boxOk 24 ⟨237, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_21 :
    ltS56_boxOk 24 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_22 :
    ltS56_boxOk 24 ⟨245, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_23 :
    ltS56_boxOk 24 ⟨249, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_24 :
    ltS56_boxOk 24 ⟨253, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_25 :
    ltS56_boxOk 24 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_26 :
    ltS56_boxOk 24 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_27 :
    ltS56_boxOk 24 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_28 :
    ltS56_boxOk 24 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_29 :
    ltS56_boxOk 24 ⟨273, 281, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_30 :
    ltS56_boxOk 24 ⟨281, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_31 :
    ltS56_boxOk 24 ⟨289, 297, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_32 :
    ltS56_boxOk 24 ⟨297, 305, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_33 :
    ltS56_boxOk 24 ⟨305, 313, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_34 :
    ltS56_boxOk 24 ⟨313, 321, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_35 :
    ltS56_boxOk 24 ⟨321, 329, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_36 :
    ltS56_boxOk 24 ⟨329, 337, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_37 :
    ltS56_boxOk 24 ⟨337, 345, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_38 :
    ltS56_boxOk 24 ⟨345, 353, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_39 :
    ltS56_boxOk 24 ⟨353, 369, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_40 :
    ltS56_boxOk 24 ⟨369, 385, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_41 :
    ltS56_boxOk 24 ⟨385, 401, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_42 :
    ltS56_boxOk 24 ⟨401, 417, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_43 :
    ltS56_boxOk 24 ⟨417, 433, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_44 :
    ltS56_boxOk 24 ⟨433, 449, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_45 :
    ltS56_boxOk 24 ⟨898, 929, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp24_46 :
    ltS56_boxOk 24 ⟨929, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      24 60 1 25 1 ltS56_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp24_46 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
