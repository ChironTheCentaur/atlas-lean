/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 7 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..34]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp30_0 :
    ltS31_boxOk 30 ⟨496, 497, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_1 :
    ltS31_boxOk 30 ⟨497, 499, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_2 :
    ltS31_boxOk 30 ⟨499, 501, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_3 :
    ltS31_boxOk 30 ⟨501, 505, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_4 :
    ltS31_boxOk 30 ⟨505, 509, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_5 :
    ltS31_boxOk 30 ⟨509, 513, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_6 :
    ltS31_boxOk 30 ⟨513, 517, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_7 :
    ltS31_boxOk 30 ⟨517, 521, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_8 :
    ltS31_boxOk 30 ⟨521, 525, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_9 :
    ltS31_boxOk 30 ⟨525, 529, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_10 :
    ltS31_boxOk 30 ⟨529, 533, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_11 :
    ltS31_boxOk 30 ⟨533, 537, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_12 :
    ltS31_boxOk 30 ⟨537, 545, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_13 :
    ltS31_boxOk 30 ⟨545, 553, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_14 :
    ltS31_boxOk 30 ⟨553, 561, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_15 :
    ltS31_boxOk 30 ⟨561, 569, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_16 :
    ltS31_boxOk 30 ⟨569, 577, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_17 :
    ltS31_boxOk 30 ⟨577, 585, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_18 :
    ltS31_boxOk 30 ⟨585, 593, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_19 :
    ltS31_boxOk 30 ⟨593, 601, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_20 :
    ltS31_boxOk 30 ⟨601, 609, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_21 :
    ltS31_boxOk 30 ⟨609, 617, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_22 :
    ltS31_boxOk 30 ⟨617, 625, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_23 :
    ltS31_boxOk 30 ⟨625, 633, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_24 :
    ltS31_boxOk 30 ⟨633, 641, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_25 :
    ltS31_boxOk 30 ⟨641, 649, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_26 :
    ltS31_boxOk 30 ⟨649, 657, 16, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_27 :
    ltS31_boxOk 30 ⟨657, 665, 16, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_28 :
    ltS31_boxOk 30 ⟨665, 673, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_29 :
    ltS31_boxOk 30 ⟨673, 681, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_30 :
    ltS31_boxOk 30 ⟨681, 689, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_31 :
    ltS31_boxOk 30 ⟨689, 697, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_32 :
    ltS31_boxOk 30 ⟨697, 713, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_33 :
    ltS31_boxOk 30 ⟨713, 729, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_34 :
    ltS31_boxOk 30 ⟨729, 745, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_35 :
    ltS31_boxOk 30 ⟨745, 761, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_36 :
    ltS31_boxOk 30 ⟨761, 777, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_37 :
    ltS31_boxOk 30 ⟨777, 793, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_38 :
    ltS31_boxOk 30 ⟨793, 809, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_39 :
    ltS31_boxOk 30 ⟨809, 825, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_40 :
    ltS31_boxOk 30 ⟨825, 841, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_41 :
    ltS31_boxOk 30 ⟨841, 857, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_42 :
    ltS31_boxOk 30 ⟨857, 889, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_43 :
    ltS31_boxOk 30 ⟨889, 921, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_44 :
    ltS31_boxOk 30 ⟨921, 953, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_45 :
    ltS31_boxOk 30 ⟨953, 985, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_46 :
    ltS31_boxOk 30 ⟨985, 1017, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_47 :
    ltS31_boxOk 30 ⟨1017, 1049, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_48 :
    ltS31_boxOk 30 ⟨1049, 1081, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_49 :
    ltS31_boxOk 30 ⟨1081, 1113, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp30_50 :
    ltS31_boxOk 30 ⟨1113, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      30 72 1 31 1 ltS31_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp30_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp32_0 :
    ltS31_boxOk 32 ⟨264, 265, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_1 :
    ltS31_boxOk 32 ⟨265, 266, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_2 :
    ltS31_boxOk 32 ⟨266, 267, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_3 :
    ltS31_boxOk 32 ⟨267, 269, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_4 :
    ltS31_boxOk 32 ⟨269, 271, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_5 :
    ltS31_boxOk 32 ⟨271, 273, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_6 :
    ltS31_boxOk 32 ⟨273, 275, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_7 :
    ltS31_boxOk 32 ⟨275, 277, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_8 :
    ltS31_boxOk 32 ⟨277, 279, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_9 :
    ltS31_boxOk 32 ⟨279, 281, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_10 :
    ltS31_boxOk 32 ⟨281, 283, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_11 :
    ltS31_boxOk 32 ⟨283, 287, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_12 :
    ltS31_boxOk 32 ⟨287, 291, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_13 :
    ltS31_boxOk 32 ⟨291, 295, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_14 :
    ltS31_boxOk 32 ⟨295, 299, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_15 :
    ltS31_boxOk 32 ⟨299, 303, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_16 :
    ltS31_boxOk 32 ⟨303, 307, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_17 :
    ltS31_boxOk 32 ⟨307, 311, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_18 :
    ltS31_boxOk 32 ⟨311, 315, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_19 :
    ltS31_boxOk 32 ⟨315, 319, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_20 :
    ltS31_boxOk 32 ⟨319, 323, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_21 :
    ltS31_boxOk 32 ⟨323, 327, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_22 :
    ltS31_boxOk 32 ⟨327, 331, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_23 :
    ltS31_boxOk 32 ⟨331, 335, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_24 :
    ltS31_boxOk 32 ⟨335, 339, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_25 :
    ltS31_boxOk 32 ⟨339, 343, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_26 :
    ltS31_boxOk 32 ⟨343, 347, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_27 :
    ltS31_boxOk 32 ⟨347, 351, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_28 :
    ltS31_boxOk 32 ⟨351, 355, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_29 :
    ltS31_boxOk 32 ⟨355, 359, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_30 :
    ltS31_boxOk 32 ⟨359, 363, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_31 :
    ltS31_boxOk 32 ⟨363, 371, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_32 :
    ltS31_boxOk 32 ⟨371, 379, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_33 :
    ltS31_boxOk 32 ⟨379, 387, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_34 :
    ltS31_boxOk 32 ⟨387, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_35 :
    ltS31_boxOk 32 ⟨395, 403, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_36 :
    ltS31_boxOk 32 ⟨403, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_37 :
    ltS31_boxOk 32 ⟨411, 419, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_38 :
    ltS31_boxOk 32 ⟨419, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_39 :
    ltS31_boxOk 32 ⟨427, 435, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_40 :
    ltS31_boxOk 32 ⟨435, 443, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_41 :
    ltS31_boxOk 32 ⟨443, 459, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_42 :
    ltS31_boxOk 32 ⟨459, 475, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_43 :
    ltS31_boxOk 32 ⟨475, 491, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_44 :
    ltS31_boxOk 32 ⟨491, 507, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_45 :
    ltS31_boxOk 32 ⟨507, 523, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_46 :
    ltS31_boxOk 32 ⟨523, 539, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_47 :
    ltS31_boxOk 32 ⟨539, 555, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp32_48 :
    ltS31_boxOk 32 ⟨555, 576, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      32 72 1 33 1 ltS31_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp32_48 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp34_0 :
    ltS31_boxOk 34 ⟨280, 281, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_1 :
    ltS31_boxOk 34 ⟨281, 282, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_2 :
    ltS31_boxOk 34 ⟨141, 142, 4, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_3 :
    ltS31_boxOk 34 ⟨142, 143, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_4 :
    ltS31_boxOk 34 ⟨143, 144, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_5 :
    ltS31_boxOk 34 ⟨144, 145, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_6 :
    ltS31_boxOk 34 ⟨145, 146, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_7 :
    ltS31_boxOk 34 ⟨146, 147, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_8 :
    ltS31_boxOk 34 ⟨147, 148, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_9 :
    ltS31_boxOk 34 ⟨148, 149, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_10 :
    ltS31_boxOk 34 ⟨149, 151, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_11 :
    ltS31_boxOk 34 ⟨151, 153, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_12 :
    ltS31_boxOk 34 ⟨153, 155, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_13 :
    ltS31_boxOk 34 ⟨155, 157, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_14 :
    ltS31_boxOk 34 ⟨157, 159, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_15 :
    ltS31_boxOk 34 ⟨159, 161, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_16 :
    ltS31_boxOk 34 ⟨161, 163, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_17 :
    ltS31_boxOk 34 ⟨163, 165, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_18 :
    ltS31_boxOk 34 ⟨165, 167, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_19 :
    ltS31_boxOk 34 ⟨167, 169, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_20 :
    ltS31_boxOk 34 ⟨169, 171, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_21 :
    ltS31_boxOk 34 ⟨171, 173, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_22 :
    ltS31_boxOk 34 ⟨173, 175, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_23 :
    ltS31_boxOk 34 ⟨175, 177, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_24 :
    ltS31_boxOk 34 ⟨177, 179, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_25 :
    ltS31_boxOk 34 ⟨179, 181, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_26 :
    ltS31_boxOk 34 ⟨181, 183, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_27 :
    ltS31_boxOk 34 ⟨183, 185, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_28 :
    ltS31_boxOk 34 ⟨185, 187, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_29 :
    ltS31_boxOk 34 ⟨187, 189, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_30 :
    ltS31_boxOk 34 ⟨189, 191, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_31 :
    ltS31_boxOk 34 ⟨191, 195, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_32 :
    ltS31_boxOk 34 ⟨195, 199, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_33 :
    ltS31_boxOk 34 ⟨199, 203, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_34 :
    ltS31_boxOk 34 ⟨203, 207, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_35 :
    ltS31_boxOk 34 ⟨207, 211, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_36 :
    ltS31_boxOk 34 ⟨211, 215, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_37 :
    ltS31_boxOk 34 ⟨215, 219, 4, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_38 :
    ltS31_boxOk 34 ⟨219, 223, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_39 :
    ltS31_boxOk 34 ⟨223, 227, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_40 :
    ltS31_boxOk 34 ⟨227, 231, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_41 :
    ltS31_boxOk 34 ⟨231, 239, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_42 :
    ltS31_boxOk 34 ⟨239, 247, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_43 :
    ltS31_boxOk 34 ⟨247, 255, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_44 :
    ltS31_boxOk 34 ⟨255, 263, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_45 :
    ltS31_boxOk 34 ⟨263, 271, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_46 :
    ltS31_boxOk 34 ⟨271, 279, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp34_47 :
    ltS31_boxOk 34 ⟨279, 288, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      34 72 1 35 1 ltS31_sp34_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp34_47 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
