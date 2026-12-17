/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 6 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..40]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp32_0 :
    ltS33_boxOk 32 ⟨264, 265, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_1 :
    ltS33_boxOk 32 ⟨265, 266, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_2 :
    ltS33_boxOk 32 ⟨266, 267, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_3 :
    ltS33_boxOk 32 ⟨267, 269, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_4 :
    ltS33_boxOk 32 ⟨269, 271, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_5 :
    ltS33_boxOk 32 ⟨271, 273, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_6 :
    ltS33_boxOk 32 ⟨273, 275, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_7 :
    ltS33_boxOk 32 ⟨275, 277, 8, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_8 :
    ltS33_boxOk 32 ⟨277, 279, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_9 :
    ltS33_boxOk 32 ⟨279, 281, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_10 :
    ltS33_boxOk 32 ⟨281, 283, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_11 :
    ltS33_boxOk 32 ⟨283, 287, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_12 :
    ltS33_boxOk 32 ⟨287, 291, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_13 :
    ltS33_boxOk 32 ⟨291, 295, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_14 :
    ltS33_boxOk 32 ⟨295, 299, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_15 :
    ltS33_boxOk 32 ⟨299, 303, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_16 :
    ltS33_boxOk 32 ⟨303, 307, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_17 :
    ltS33_boxOk 32 ⟨307, 311, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_18 :
    ltS33_boxOk 32 ⟨311, 315, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_19 :
    ltS33_boxOk 32 ⟨315, 319, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_20 :
    ltS33_boxOk 32 ⟨319, 323, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_21 :
    ltS33_boxOk 32 ⟨323, 327, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_22 :
    ltS33_boxOk 32 ⟨327, 331, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_23 :
    ltS33_boxOk 32 ⟨331, 335, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_24 :
    ltS33_boxOk 32 ⟨335, 339, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_25 :
    ltS33_boxOk 32 ⟨339, 343, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_26 :
    ltS33_boxOk 32 ⟨343, 347, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_27 :
    ltS33_boxOk 32 ⟨347, 351, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_28 :
    ltS33_boxOk 32 ⟨351, 355, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_29 :
    ltS33_boxOk 32 ⟨355, 359, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_30 :
    ltS33_boxOk 32 ⟨359, 363, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_31 :
    ltS33_boxOk 32 ⟨363, 371, 8, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_32 :
    ltS33_boxOk 32 ⟨371, 379, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_33 :
    ltS33_boxOk 32 ⟨379, 387, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_34 :
    ltS33_boxOk 32 ⟨387, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_35 :
    ltS33_boxOk 32 ⟨395, 403, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_36 :
    ltS33_boxOk 32 ⟨403, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_37 :
    ltS33_boxOk 32 ⟨411, 419, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_38 :
    ltS33_boxOk 32 ⟨419, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_39 :
    ltS33_boxOk 32 ⟨427, 435, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_40 :
    ltS33_boxOk 32 ⟨435, 443, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_41 :
    ltS33_boxOk 32 ⟨443, 459, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_42 :
    ltS33_boxOk 32 ⟨459, 475, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_43 :
    ltS33_boxOk 32 ⟨475, 491, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_44 :
    ltS33_boxOk 32 ⟨491, 507, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_45 :
    ltS33_boxOk 32 ⟨507, 523, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_46 :
    ltS33_boxOk 32 ⟨523, 539, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_47 :
    ltS33_boxOk 32 ⟨539, 555, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp32_48 :
    ltS33_boxOk 32 ⟨555, 576, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      32 72 1 33 1 ltS33_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp32_48 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp34_0 :
    ltS33_boxOk 34 ⟨280, 281, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_1 :
    ltS33_boxOk 34 ⟨281, 282, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_2 :
    ltS33_boxOk 34 ⟨141, 142, 4, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_3 :
    ltS33_boxOk 34 ⟨142, 143, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_4 :
    ltS33_boxOk 34 ⟨143, 144, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_5 :
    ltS33_boxOk 34 ⟨144, 145, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_6 :
    ltS33_boxOk 34 ⟨145, 146, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_7 :
    ltS33_boxOk 34 ⟨146, 147, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_8 :
    ltS33_boxOk 34 ⟨147, 148, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_9 :
    ltS33_boxOk 34 ⟨148, 149, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_10 :
    ltS33_boxOk 34 ⟨149, 151, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_11 :
    ltS33_boxOk 34 ⟨151, 153, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_12 :
    ltS33_boxOk 34 ⟨153, 155, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_13 :
    ltS33_boxOk 34 ⟨155, 157, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_14 :
    ltS33_boxOk 34 ⟨157, 159, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_15 :
    ltS33_boxOk 34 ⟨159, 161, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_16 :
    ltS33_boxOk 34 ⟨161, 163, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_17 :
    ltS33_boxOk 34 ⟨163, 165, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_18 :
    ltS33_boxOk 34 ⟨165, 167, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_19 :
    ltS33_boxOk 34 ⟨167, 169, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_20 :
    ltS33_boxOk 34 ⟨169, 171, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_21 :
    ltS33_boxOk 34 ⟨171, 173, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_22 :
    ltS33_boxOk 34 ⟨173, 175, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_23 :
    ltS33_boxOk 34 ⟨175, 177, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_24 :
    ltS33_boxOk 34 ⟨177, 179, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_25 :
    ltS33_boxOk 34 ⟨179, 181, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_26 :
    ltS33_boxOk 34 ⟨181, 183, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_27 :
    ltS33_boxOk 34 ⟨183, 185, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_28 :
    ltS33_boxOk 34 ⟨185, 187, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_29 :
    ltS33_boxOk 34 ⟨187, 189, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_30 :
    ltS33_boxOk 34 ⟨189, 191, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_31 :
    ltS33_boxOk 34 ⟨191, 195, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_32 :
    ltS33_boxOk 34 ⟨195, 199, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_33 :
    ltS33_boxOk 34 ⟨199, 203, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_34 :
    ltS33_boxOk 34 ⟨203, 207, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_35 :
    ltS33_boxOk 34 ⟨207, 211, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_36 :
    ltS33_boxOk 34 ⟨211, 215, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_37 :
    ltS33_boxOk 34 ⟨215, 219, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_38 :
    ltS33_boxOk 34 ⟨219, 223, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_39 :
    ltS33_boxOk 34 ⟨223, 227, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_40 :
    ltS33_boxOk 34 ⟨227, 231, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_41 :
    ltS33_boxOk 34 ⟨231, 239, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_42 :
    ltS33_boxOk 34 ⟨239, 247, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_43 :
    ltS33_boxOk 34 ⟨247, 255, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_44 :
    ltS33_boxOk 34 ⟨255, 263, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_45 :
    ltS33_boxOk 34 ⟨263, 271, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_46 :
    ltS33_boxOk 34 ⟨271, 279, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp34_47 :
    ltS33_boxOk 34 ⟨279, 288, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      34 72 1 35 1 ltS33_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp34_47 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp36_0 :
    ltS33_boxOk 36 ⟨296, 297, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_1 :
    ltS33_boxOk 36 ⟨297, 298, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_2 :
    ltS33_boxOk 36 ⟨149, 150, 4, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_3 :
    ltS33_boxOk 36 ⟨150, 151, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_4 :
    ltS33_boxOk 36 ⟨151, 152, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_5 :
    ltS33_boxOk 36 ⟨152, 153, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_6 :
    ltS33_boxOk 36 ⟨153, 154, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_7 :
    ltS33_boxOk 36 ⟨154, 155, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_8 :
    ltS33_boxOk 36 ⟨155, 156, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_9 :
    ltS33_boxOk 36 ⟨156, 157, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_10 :
    ltS33_boxOk 36 ⟨157, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_11 :
    ltS33_boxOk 36 ⟨159, 161, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_12 :
    ltS33_boxOk 36 ⟨161, 163, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_13 :
    ltS33_boxOk 36 ⟨163, 165, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_14 :
    ltS33_boxOk 36 ⟨165, 167, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_15 :
    ltS33_boxOk 36 ⟨167, 169, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_16 :
    ltS33_boxOk 36 ⟨169, 171, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_17 :
    ltS33_boxOk 36 ⟨171, 173, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_18 :
    ltS33_boxOk 36 ⟨173, 175, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_19 :
    ltS33_boxOk 36 ⟨175, 177, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_20 :
    ltS33_boxOk 36 ⟨177, 179, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_21 :
    ltS33_boxOk 36 ⟨179, 181, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_22 :
    ltS33_boxOk 36 ⟨181, 183, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_23 :
    ltS33_boxOk 36 ⟨183, 185, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_24 :
    ltS33_boxOk 36 ⟨185, 187, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_25 :
    ltS33_boxOk 36 ⟨187, 189, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_26 :
    ltS33_boxOk 36 ⟨189, 191, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_27 :
    ltS33_boxOk 36 ⟨191, 193, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_28 :
    ltS33_boxOk 36 ⟨193, 195, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_29 :
    ltS33_boxOk 36 ⟨195, 197, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_30 :
    ltS33_boxOk 36 ⟨197, 199, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_31 :
    ltS33_boxOk 36 ⟨199, 203, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_32 :
    ltS33_boxOk 36 ⟨203, 207, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_33 :
    ltS33_boxOk 36 ⟨207, 211, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_34 :
    ltS33_boxOk 36 ⟨211, 215, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_35 :
    ltS33_boxOk 36 ⟨215, 219, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_36 :
    ltS33_boxOk 36 ⟨219, 223, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_37 :
    ltS33_boxOk 36 ⟨223, 227, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_38 :
    ltS33_boxOk 36 ⟨227, 231, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_39 :
    ltS33_boxOk 36 ⟨231, 235, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_40 :
    ltS33_boxOk 36 ⟨235, 239, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_41 :
    ltS33_boxOk 36 ⟨239, 247, 4, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_42 :
    ltS33_boxOk 36 ⟨247, 255, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_43 :
    ltS33_boxOk 36 ⟨255, 263, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_44 :
    ltS33_boxOk 36 ⟨263, 271, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_45 :
    ltS33_boxOk 36 ⟨271, 279, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp36_46 :
    ltS33_boxOk 36 ⟨279, 288, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      36 72 1 37 1 ltS33_sp36_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp36_46 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp38_0 :
    ltS33_boxOk 38 ⟨312, 313, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_1 :
    ltS33_boxOk 38 ⟨313, 314, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_2 :
    ltS33_boxOk 38 ⟨157, 158, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_3 :
    ltS33_boxOk 38 ⟨158, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_4 :
    ltS33_boxOk 38 ⟨159, 160, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_5 :
    ltS33_boxOk 38 ⟨160, 161, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_6 :
    ltS33_boxOk 38 ⟨161, 162, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_7 :
    ltS33_boxOk 38 ⟨162, 163, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_8 :
    ltS33_boxOk 38 ⟨163, 164, 4, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_9 :
    ltS33_boxOk 38 ⟨82, 83, 2, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_10 :
    ltS33_boxOk 38 ⟨83, 84, 2, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_11 :
    ltS33_boxOk 38 ⟨84, 85, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_12 :
    ltS33_boxOk 38 ⟨85, 86, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_13 :
    ltS33_boxOk 38 ⟨86, 87, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_14 :
    ltS33_boxOk 38 ⟨87, 88, 2, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_15 :
    ltS33_boxOk 38 ⟨88, 89, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_16 :
    ltS33_boxOk 38 ⟨89, 90, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_17 :
    ltS33_boxOk 38 ⟨90, 91, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_18 :
    ltS33_boxOk 38 ⟨91, 92, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_19 :
    ltS33_boxOk 38 ⟨92, 93, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_20 :
    ltS33_boxOk 38 ⟨93, 94, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_21 :
    ltS33_boxOk 38 ⟨94, 95, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_22 :
    ltS33_boxOk 38 ⟨95, 96, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_23 :
    ltS33_boxOk 38 ⟨96, 97, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_24 :
    ltS33_boxOk 38 ⟨97, 98, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_25 :
    ltS33_boxOk 38 ⟨98, 99, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_26 :
    ltS33_boxOk 38 ⟨99, 100, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_27 :
    ltS33_boxOk 38 ⟨100, 101, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_28 :
    ltS33_boxOk 38 ⟨101, 102, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_29 :
    ltS33_boxOk 38 ⟨102, 103, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_30 :
    ltS33_boxOk 38 ⟨103, 104, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_31 :
    ltS33_boxOk 38 ⟨52, 53, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_32 :
    ltS33_boxOk 38 ⟨53, 54, 1, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_33 :
    ltS33_boxOk 38 ⟨54, 55, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_34 :
    ltS33_boxOk 38 ⟨55, 56, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_35 :
    ltS33_boxOk 38 ⟨56, 57, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_36 :
    ltS33_boxOk 38 ⟨57, 58, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_37 :
    ltS33_boxOk 38 ⟨58, 59, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_38 :
    ltS33_boxOk 38 ⟨59, 60, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_39 :
    ltS33_boxOk 38 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_40 :
    ltS33_boxOk 38 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_41 :
    ltS33_boxOk 38 ⟨62, 64, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_42 :
    ltS33_boxOk 38 ⟨64, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_43 :
    ltS33_boxOk 38 ⟨66, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_44 :
    ltS33_boxOk 38 ⟨68, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp38_45 :
    ltS33_boxOk 38 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp38_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      38 72 1 39 1 ltS33_sp38_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp38_45 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp40_0 :
    ltS33_boxOk 40 ⟨328, 329, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_1 :
    ltS33_boxOk 40 ⟨329, 330, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_2 :
    ltS33_boxOk 40 ⟨165, 166, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_3 :
    ltS33_boxOk 40 ⟨166, 167, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_4 :
    ltS33_boxOk 40 ⟨167, 168, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_5 :
    ltS33_boxOk 40 ⟨168, 169, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_6 :
    ltS33_boxOk 40 ⟨169, 170, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_7 :
    ltS33_boxOk 40 ⟨170, 171, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_8 :
    ltS33_boxOk 40 ⟨171, 172, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_9 :
    ltS33_boxOk 40 ⟨86, 87, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_10 :
    ltS33_boxOk 40 ⟨87, 88, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_11 :
    ltS33_boxOk 40 ⟨88, 89, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_12 :
    ltS33_boxOk 40 ⟨89, 90, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_13 :
    ltS33_boxOk 40 ⟨90, 91, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_14 :
    ltS33_boxOk 40 ⟨91, 92, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_15 :
    ltS33_boxOk 40 ⟨92, 93, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_16 :
    ltS33_boxOk 40 ⟨93, 94, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_17 :
    ltS33_boxOk 40 ⟨94, 95, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_18 :
    ltS33_boxOk 40 ⟨95, 96, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_19 :
    ltS33_boxOk 40 ⟨96, 97, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_20 :
    ltS33_boxOk 40 ⟨97, 98, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_21 :
    ltS33_boxOk 40 ⟨98, 99, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_22 :
    ltS33_boxOk 40 ⟨99, 100, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_23 :
    ltS33_boxOk 40 ⟨100, 101, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_24 :
    ltS33_boxOk 40 ⟨101, 102, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_25 :
    ltS33_boxOk 40 ⟨102, 103, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_26 :
    ltS33_boxOk 40 ⟨103, 104, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_27 :
    ltS33_boxOk 40 ⟨104, 105, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_28 :
    ltS33_boxOk 40 ⟨105, 106, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_29 :
    ltS33_boxOk 40 ⟨106, 107, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_30 :
    ltS33_boxOk 40 ⟨107, 108, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_31 :
    ltS33_boxOk 40 ⟨54, 55, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_32 :
    ltS33_boxOk 40 ⟨55, 56, 1, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_33 :
    ltS33_boxOk 40 ⟨56, 57, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_34 :
    ltS33_boxOk 40 ⟨57, 58, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_35 :
    ltS33_boxOk 40 ⟨58, 59, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_36 :
    ltS33_boxOk 40 ⟨59, 60, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_37 :
    ltS33_boxOk 40 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_38 :
    ltS33_boxOk 40 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_39 :
    ltS33_boxOk 40 ⟨62, 63, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_40 :
    ltS33_boxOk 40 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_41 :
    ltS33_boxOk 40 ⟨64, 66, 1, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_42 :
    ltS33_boxOk 40 ⟨66, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_43 :
    ltS33_boxOk 40 ⟨68, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp40_44 :
    ltS33_boxOk 40 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      40 72 1 41 1 ltS33_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp40_44 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
