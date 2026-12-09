/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 6 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..16]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp14_0 :
    ltS1abba_boxOk 14 ⟨480, 481, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_1 :
    ltS1abba_boxOk 14 ⟨481, 482, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_2 :
    ltS1abba_boxOk 14 ⟨482, 483, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_3 :
    ltS1abba_boxOk 14 ⟨483, 484, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_4 :
    ltS1abba_boxOk 14 ⟨484, 485, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_5 :
    ltS1abba_boxOk 14 ⟨485, 486, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_6 :
    ltS1abba_boxOk 14 ⟨486, 487, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_7 :
    ltS1abba_boxOk 14 ⟨487, 488, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_8 :
    ltS1abba_boxOk 14 ⟨488, 489, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_9 :
    ltS1abba_boxOk 14 ⟨489, 490, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_10 :
    ltS1abba_boxOk 14 ⟨490, 491, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_11 :
    ltS1abba_boxOk 14 ⟨491, 493, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_12 :
    ltS1abba_boxOk 14 ⟨493, 495, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_13 :
    ltS1abba_boxOk 14 ⟨495, 497, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_14 :
    ltS1abba_boxOk 14 ⟨497, 499, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_15 :
    ltS1abba_boxOk 14 ⟨499, 501, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_16 :
    ltS1abba_boxOk 14 ⟨501, 503, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_17 :
    ltS1abba_boxOk 14 ⟨503, 505, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_18 :
    ltS1abba_boxOk 14 ⟨505, 507, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_19 :
    ltS1abba_boxOk 14 ⟨507, 509, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_20 :
    ltS1abba_boxOk 14 ⟨509, 511, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_21 :
    ltS1abba_boxOk 14 ⟨511, 513, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_22 :
    ltS1abba_boxOk 14 ⟨513, 515, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_23 :
    ltS1abba_boxOk 14 ⟨515, 517, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_24 :
    ltS1abba_boxOk 14 ⟨517, 519, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_25 :
    ltS1abba_boxOk 14 ⟨519, 521, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_26 :
    ltS1abba_boxOk 14 ⟨521, 523, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_27 :
    ltS1abba_boxOk 14 ⟨523, 527, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_28 :
    ltS1abba_boxOk 14 ⟨527, 531, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_29 :
    ltS1abba_boxOk 14 ⟨531, 535, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_30 :
    ltS1abba_boxOk 14 ⟨535, 539, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_31 :
    ltS1abba_boxOk 14 ⟨539, 543, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_32 :
    ltS1abba_boxOk 14 ⟨543, 547, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_33 :
    ltS1abba_boxOk 14 ⟨547, 551, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_34 :
    ltS1abba_boxOk 14 ⟨551, 555, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_35 :
    ltS1abba_boxOk 14 ⟨555, 559, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_36 :
    ltS1abba_boxOk 14 ⟨559, 563, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_37 :
    ltS1abba_boxOk 14 ⟨563, 567, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_38 :
    ltS1abba_boxOk 14 ⟨567, 571, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_39 :
    ltS1abba_boxOk 14 ⟨571, 575, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_40 :
    ltS1abba_boxOk 14 ⟨575, 579, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_41 :
    ltS1abba_boxOk 14 ⟨579, 583, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_42 :
    ltS1abba_boxOk 14 ⟨583, 587, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_43 :
    ltS1abba_boxOk 14 ⟨587, 595, 32, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_44 :
    ltS1abba_boxOk 14 ⟨595, 603, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_45 :
    ltS1abba_boxOk 14 ⟨603, 611, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_46 :
    ltS1abba_boxOk 14 ⟨611, 619, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_47 :
    ltS1abba_boxOk 14 ⟨619, 627, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_48 :
    ltS1abba_boxOk 14 ⟨627, 635, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_49 :
    ltS1abba_boxOk 14 ⟨635, 643, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_50 :
    ltS1abba_boxOk 14 ⟨643, 651, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_51 :
    ltS1abba_boxOk 14 ⟨651, 659, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_52 :
    ltS1abba_boxOk 14 ⟨659, 667, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_53 :
    ltS1abba_boxOk 14 ⟨667, 675, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_54 :
    ltS1abba_boxOk 14 ⟨675, 683, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_55 :
    ltS1abba_boxOk 14 ⟨683, 699, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_56 :
    ltS1abba_boxOk 14 ⟨699, 715, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_57 :
    ltS1abba_boxOk 14 ⟨715, 731, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_58 :
    ltS1abba_boxOk 14 ⟨731, 747, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_59 :
    ltS1abba_boxOk 14 ⟨747, 763, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_60 :
    ltS1abba_boxOk 14 ⟨763, 779, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_61 :
    ltS1abba_boxOk 14 ⟨779, 795, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_62 :
    ltS1abba_boxOk 14 ⟨795, 811, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_63 :
    ltS1abba_boxOk 14 ⟨811, 827, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_64 :
    ltS1abba_boxOk 14 ⟨827, 843, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_65 :
    ltS1abba_boxOk 14 ⟨843, 875, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_66 :
    ltS1abba_boxOk 14 ⟨875, 907, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_67 :
    ltS1abba_boxOk 14 ⟨907, 939, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_68 :
    ltS1abba_boxOk 14 ⟨939, 971, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_69 :
    ltS1abba_boxOk 14 ⟨971, 1003, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_70 :
    ltS1abba_boxOk 14 ⟨1003, 1035, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_71 :
    ltS1abba_boxOk 14 ⟨1035, 1067, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_72 :
    ltS1abba_boxOk 14 ⟨1067, 1099, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_73 :
    ltS1abba_boxOk 14 ⟨1099, 1131, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_74 :
    ltS1abba_boxOk 14 ⟨1131, 1195, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_75 :
    ltS1abba_boxOk 14 ⟨2390, 2475, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp14_76 :
    ltS1abba_boxOk 14 ⟨2475, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      14 40 1 15 1 ltS1abba_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp14_76 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1abba_sp16_0 :
    ltS1abba_boxOk 16 ⟨272, 273, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_1 :
    ltS1abba_boxOk 16 ⟨273, 274, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_2 :
    ltS1abba_boxOk 16 ⟨274, 275, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_3 :
    ltS1abba_boxOk 16 ⟨275, 276, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_4 :
    ltS1abba_boxOk 16 ⟨276, 277, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_5 :
    ltS1abba_boxOk 16 ⟨277, 278, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_6 :
    ltS1abba_boxOk 16 ⟨278, 279, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_7 :
    ltS1abba_boxOk 16 ⟨279, 280, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_8 :
    ltS1abba_boxOk 16 ⟨280, 281, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_9 :
    ltS1abba_boxOk 16 ⟨281, 282, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_10 :
    ltS1abba_boxOk 16 ⟨282, 283, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_11 :
    ltS1abba_boxOk 16 ⟨283, 284, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_12 :
    ltS1abba_boxOk 16 ⟨284, 285, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_13 :
    ltS1abba_boxOk 16 ⟨285, 287, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_14 :
    ltS1abba_boxOk 16 ⟨287, 289, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_15 :
    ltS1abba_boxOk 16 ⟨289, 291, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_16 :
    ltS1abba_boxOk 16 ⟨291, 293, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_17 :
    ltS1abba_boxOk 16 ⟨293, 295, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_18 :
    ltS1abba_boxOk 16 ⟨295, 297, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_19 :
    ltS1abba_boxOk 16 ⟨297, 299, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_20 :
    ltS1abba_boxOk 16 ⟨299, 301, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_21 :
    ltS1abba_boxOk 16 ⟨301, 303, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_22 :
    ltS1abba_boxOk 16 ⟨303, 305, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_23 :
    ltS1abba_boxOk 16 ⟨305, 307, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_24 :
    ltS1abba_boxOk 16 ⟨307, 309, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_25 :
    ltS1abba_boxOk 16 ⟨309, 311, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_26 :
    ltS1abba_boxOk 16 ⟨311, 313, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_27 :
    ltS1abba_boxOk 16 ⟨313, 317, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_28 :
    ltS1abba_boxOk 16 ⟨317, 321, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_29 :
    ltS1abba_boxOk 16 ⟨321, 325, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_30 :
    ltS1abba_boxOk 16 ⟨325, 329, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_31 :
    ltS1abba_boxOk 16 ⟨329, 333, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_32 :
    ltS1abba_boxOk 16 ⟨333, 337, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_33 :
    ltS1abba_boxOk 16 ⟨337, 341, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_34 :
    ltS1abba_boxOk 16 ⟨341, 345, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_35 :
    ltS1abba_boxOk 16 ⟨345, 349, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_36 :
    ltS1abba_boxOk 16 ⟨349, 353, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_37 :
    ltS1abba_boxOk 16 ⟨353, 357, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_38 :
    ltS1abba_boxOk 16 ⟨357, 361, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_39 :
    ltS1abba_boxOk 16 ⟨361, 369, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_40 :
    ltS1abba_boxOk 16 ⟨369, 377, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_41 :
    ltS1abba_boxOk 16 ⟨377, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_42 :
    ltS1abba_boxOk 16 ⟨385, 393, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_43 :
    ltS1abba_boxOk 16 ⟨393, 401, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_44 :
    ltS1abba_boxOk 16 ⟨401, 409, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_45 :
    ltS1abba_boxOk 16 ⟨409, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_46 :
    ltS1abba_boxOk 16 ⟨417, 425, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_47 :
    ltS1abba_boxOk 16 ⟨425, 433, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_48 :
    ltS1abba_boxOk 16 ⟨433, 441, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_49 :
    ltS1abba_boxOk 16 ⟨441, 457, 16, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_50 :
    ltS1abba_boxOk 16 ⟨457, 473, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_51 :
    ltS1abba_boxOk 16 ⟨473, 489, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_52 :
    ltS1abba_boxOk 16 ⟨489, 505, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_53 :
    ltS1abba_boxOk 16 ⟨505, 521, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_54 :
    ltS1abba_boxOk 16 ⟨521, 537, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_55 :
    ltS1abba_boxOk 16 ⟨537, 553, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_56 :
    ltS1abba_boxOk 16 ⟨553, 569, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_57 :
    ltS1abba_boxOk 16 ⟨569, 585, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_58 :
    ltS1abba_boxOk 16 ⟨585, 617, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp16_59 :
    ltS1abba_boxOk 16 ⟨617, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1abba_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      16 40 1 17 1 ltS1abba_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp16_59 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
