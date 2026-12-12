/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 7 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..32]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp28_0 :
    ltS30_boxOk 28 ⟨464, 465, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_1 :
    ltS30_boxOk 28 ⟨465, 467, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_2 :
    ltS30_boxOk 28 ⟨467, 469, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_3 :
    ltS30_boxOk 28 ⟨469, 473, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_4 :
    ltS30_boxOk 28 ⟨473, 477, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_5 :
    ltS30_boxOk 28 ⟨477, 481, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_6 :
    ltS30_boxOk 28 ⟨481, 485, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_7 :
    ltS30_boxOk 28 ⟨485, 489, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_8 :
    ltS30_boxOk 28 ⟨489, 493, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_9 :
    ltS30_boxOk 28 ⟨493, 497, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_10 :
    ltS30_boxOk 28 ⟨497, 501, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_11 :
    ltS30_boxOk 28 ⟨501, 505, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_12 :
    ltS30_boxOk 28 ⟨505, 513, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_13 :
    ltS30_boxOk 28 ⟨513, 521, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_14 :
    ltS30_boxOk 28 ⟨521, 529, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_15 :
    ltS30_boxOk 28 ⟨529, 537, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_16 :
    ltS30_boxOk 28 ⟨537, 545, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_17 :
    ltS30_boxOk 28 ⟨545, 553, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_18 :
    ltS30_boxOk 28 ⟨553, 561, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_19 :
    ltS30_boxOk 28 ⟨561, 569, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_20 :
    ltS30_boxOk 28 ⟨569, 577, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_21 :
    ltS30_boxOk 28 ⟨577, 585, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_22 :
    ltS30_boxOk 28 ⟨585, 593, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_23 :
    ltS30_boxOk 28 ⟨593, 601, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_24 :
    ltS30_boxOk 28 ⟨601, 609, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_25 :
    ltS30_boxOk 28 ⟨609, 617, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_26 :
    ltS30_boxOk 28 ⟨617, 625, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_27 :
    ltS30_boxOk 28 ⟨625, 633, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_28 :
    ltS30_boxOk 28 ⟨633, 641, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_29 :
    ltS30_boxOk 28 ⟨641, 649, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_30 :
    ltS30_boxOk 28 ⟨649, 657, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_31 :
    ltS30_boxOk 28 ⟨657, 673, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_32 :
    ltS30_boxOk 28 ⟨673, 689, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_33 :
    ltS30_boxOk 28 ⟨689, 705, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_34 :
    ltS30_boxOk 28 ⟨705, 721, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_35 :
    ltS30_boxOk 28 ⟨721, 737, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_36 :
    ltS30_boxOk 28 ⟨737, 753, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_37 :
    ltS30_boxOk 28 ⟨753, 769, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_38 :
    ltS30_boxOk 28 ⟨769, 785, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_39 :
    ltS30_boxOk 28 ⟨785, 801, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_40 :
    ltS30_boxOk 28 ⟨801, 817, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_41 :
    ltS30_boxOk 28 ⟨817, 849, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_42 :
    ltS30_boxOk 28 ⟨849, 881, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_43 :
    ltS30_boxOk 28 ⟨881, 913, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_44 :
    ltS30_boxOk 28 ⟨913, 945, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_45 :
    ltS30_boxOk 28 ⟨945, 977, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_46 :
    ltS30_boxOk 28 ⟨977, 1009, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_47 :
    ltS30_boxOk 28 ⟨1009, 1041, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_48 :
    ltS30_boxOk 28 ⟨1041, 1073, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_49 :
    ltS30_boxOk 28 ⟨1073, 1105, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp28_50 :
    ltS30_boxOk 28 ⟨1105, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      28 72 1 29 1 ltS30_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp28_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp30_0 :
    ltS30_boxOk 30 ⟨248, 249, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_1 :
    ltS30_boxOk 30 ⟨249, 250, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_2 :
    ltS30_boxOk 30 ⟨250, 251, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_3 :
    ltS30_boxOk 30 ⟨251, 253, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_4 :
    ltS30_boxOk 30 ⟨253, 255, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_5 :
    ltS30_boxOk 30 ⟨255, 257, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_6 :
    ltS30_boxOk 30 ⟨257, 259, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_7 :
    ltS30_boxOk 30 ⟨259, 261, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_8 :
    ltS30_boxOk 30 ⟨261, 263, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_9 :
    ltS30_boxOk 30 ⟨263, 265, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_10 :
    ltS30_boxOk 30 ⟨265, 267, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_11 :
    ltS30_boxOk 30 ⟨267, 271, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_12 :
    ltS30_boxOk 30 ⟨271, 275, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_13 :
    ltS30_boxOk 30 ⟨275, 279, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_14 :
    ltS30_boxOk 30 ⟨279, 283, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_15 :
    ltS30_boxOk 30 ⟨283, 287, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_16 :
    ltS30_boxOk 30 ⟨287, 291, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_17 :
    ltS30_boxOk 30 ⟨291, 295, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_18 :
    ltS30_boxOk 30 ⟨295, 299, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_19 :
    ltS30_boxOk 30 ⟨299, 303, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_20 :
    ltS30_boxOk 30 ⟨303, 307, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_21 :
    ltS30_boxOk 30 ⟨307, 311, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_22 :
    ltS30_boxOk 30 ⟨311, 315, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_23 :
    ltS30_boxOk 30 ⟨315, 319, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_24 :
    ltS30_boxOk 30 ⟨319, 323, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_25 :
    ltS30_boxOk 30 ⟨323, 327, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_26 :
    ltS30_boxOk 30 ⟨327, 331, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_27 :
    ltS30_boxOk 30 ⟨331, 335, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_28 :
    ltS30_boxOk 30 ⟨335, 339, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_29 :
    ltS30_boxOk 30 ⟨339, 343, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_30 :
    ltS30_boxOk 30 ⟨343, 347, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_31 :
    ltS30_boxOk 30 ⟨347, 355, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_32 :
    ltS30_boxOk 30 ⟨355, 363, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_33 :
    ltS30_boxOk 30 ⟨363, 371, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_34 :
    ltS30_boxOk 30 ⟨371, 379, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_35 :
    ltS30_boxOk 30 ⟨379, 387, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_36 :
    ltS30_boxOk 30 ⟨387, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_37 :
    ltS30_boxOk 30 ⟨395, 403, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_38 :
    ltS30_boxOk 30 ⟨403, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_39 :
    ltS30_boxOk 30 ⟨411, 419, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_40 :
    ltS30_boxOk 30 ⟨419, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_41 :
    ltS30_boxOk 30 ⟨427, 443, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_42 :
    ltS30_boxOk 30 ⟨443, 459, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_43 :
    ltS30_boxOk 30 ⟨459, 475, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_44 :
    ltS30_boxOk 30 ⟨475, 491, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_45 :
    ltS30_boxOk 30 ⟨491, 507, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_46 :
    ltS30_boxOk 30 ⟨507, 523, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_47 :
    ltS30_boxOk 30 ⟨523, 539, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_48 :
    ltS30_boxOk 30 ⟨539, 555, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp30_49 :
    ltS30_boxOk 30 ⟨555, 576, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      30 72 1 31 1 ltS30_sp30_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp30_49 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp32_0 :
    ltS30_boxOk 32 ⟨264, 265, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_1 :
    ltS30_boxOk 32 ⟨265, 266, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_2 :
    ltS30_boxOk 32 ⟨266, 267, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_3 :
    ltS30_boxOk 32 ⟨267, 269, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_4 :
    ltS30_boxOk 32 ⟨269, 271, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_5 :
    ltS30_boxOk 32 ⟨271, 273, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_6 :
    ltS30_boxOk 32 ⟨273, 275, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_7 :
    ltS30_boxOk 32 ⟨275, 277, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_8 :
    ltS30_boxOk 32 ⟨277, 279, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_9 :
    ltS30_boxOk 32 ⟨279, 281, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_10 :
    ltS30_boxOk 32 ⟨281, 283, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_11 :
    ltS30_boxOk 32 ⟨283, 287, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_12 :
    ltS30_boxOk 32 ⟨287, 291, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_13 :
    ltS30_boxOk 32 ⟨291, 295, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_14 :
    ltS30_boxOk 32 ⟨295, 299, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_15 :
    ltS30_boxOk 32 ⟨299, 303, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_16 :
    ltS30_boxOk 32 ⟨303, 307, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_17 :
    ltS30_boxOk 32 ⟨307, 311, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_18 :
    ltS30_boxOk 32 ⟨311, 315, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_19 :
    ltS30_boxOk 32 ⟨315, 319, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_20 :
    ltS30_boxOk 32 ⟨319, 323, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_21 :
    ltS30_boxOk 32 ⟨323, 327, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_22 :
    ltS30_boxOk 32 ⟨327, 331, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_23 :
    ltS30_boxOk 32 ⟨331, 335, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_24 :
    ltS30_boxOk 32 ⟨335, 339, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_25 :
    ltS30_boxOk 32 ⟨339, 343, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_26 :
    ltS30_boxOk 32 ⟨343, 347, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_27 :
    ltS30_boxOk 32 ⟨347, 351, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_28 :
    ltS30_boxOk 32 ⟨351, 355, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_29 :
    ltS30_boxOk 32 ⟨355, 359, 8, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_30 :
    ltS30_boxOk 32 ⟨359, 363, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_31 :
    ltS30_boxOk 32 ⟨363, 371, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_32 :
    ltS30_boxOk 32 ⟨371, 379, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_33 :
    ltS30_boxOk 32 ⟨379, 387, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_34 :
    ltS30_boxOk 32 ⟨387, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_35 :
    ltS30_boxOk 32 ⟨395, 403, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_36 :
    ltS30_boxOk 32 ⟨403, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_37 :
    ltS30_boxOk 32 ⟨411, 419, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_38 :
    ltS30_boxOk 32 ⟨419, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_39 :
    ltS30_boxOk 32 ⟨427, 435, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_40 :
    ltS30_boxOk 32 ⟨435, 443, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_41 :
    ltS30_boxOk 32 ⟨443, 459, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_42 :
    ltS30_boxOk 32 ⟨459, 475, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_43 :
    ltS30_boxOk 32 ⟨475, 491, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_44 :
    ltS30_boxOk 32 ⟨491, 507, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_45 :
    ltS30_boxOk 32 ⟨507, 523, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_46 :
    ltS30_boxOk 32 ⟨523, 539, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_47 :
    ltS30_boxOk 32 ⟨539, 555, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp32_48 :
    ltS30_boxOk 32 ⟨555, 576, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      32 72 1 33 1 ltS30_sp32_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp32_48 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
