/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 4 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..20]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp14_0 :
    ltS33_boxOk 14 ⟨480, 481, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_1 :
    ltS33_boxOk 14 ⟨481, 483, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_2 :
    ltS33_boxOk 14 ⟨483, 487, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_3 :
    ltS33_boxOk 14 ⟨487, 491, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_4 :
    ltS33_boxOk 14 ⟨491, 495, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_5 :
    ltS33_boxOk 14 ⟨495, 499, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_6 :
    ltS33_boxOk 14 ⟨499, 503, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_7 :
    ltS33_boxOk 14 ⟨503, 511, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_8 :
    ltS33_boxOk 14 ⟨511, 519, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_9 :
    ltS33_boxOk 14 ⟨519, 527, 32, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_10 :
    ltS33_boxOk 14 ⟨527, 535, 32, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_11 :
    ltS33_boxOk 14 ⟨535, 543, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_12 :
    ltS33_boxOk 14 ⟨543, 551, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_13 :
    ltS33_boxOk 14 ⟨551, 559, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_14 :
    ltS33_boxOk 14 ⟨559, 567, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_15 :
    ltS33_boxOk 14 ⟨567, 575, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_16 :
    ltS33_boxOk 14 ⟨575, 583, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_17 :
    ltS33_boxOk 14 ⟨583, 591, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_18 :
    ltS33_boxOk 14 ⟨591, 599, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_19 :
    ltS33_boxOk 14 ⟨599, 607, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_20 :
    ltS33_boxOk 14 ⟨607, 615, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_21 :
    ltS33_boxOk 14 ⟨615, 623, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_22 :
    ltS33_boxOk 14 ⟨623, 631, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_23 :
    ltS33_boxOk 14 ⟨631, 639, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_24 :
    ltS33_boxOk 14 ⟨639, 647, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_25 :
    ltS33_boxOk 14 ⟨647, 655, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_26 :
    ltS33_boxOk 14 ⟨655, 671, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_27 :
    ltS33_boxOk 14 ⟨671, 687, 32, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_28 :
    ltS33_boxOk 14 ⟨687, 703, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_29 :
    ltS33_boxOk 14 ⟨703, 719, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_30 :
    ltS33_boxOk 14 ⟨719, 735, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_31 :
    ltS33_boxOk 14 ⟨735, 751, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_32 :
    ltS33_boxOk 14 ⟨751, 767, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_33 :
    ltS33_boxOk 14 ⟨767, 783, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_34 :
    ltS33_boxOk 14 ⟨783, 799, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_35 :
    ltS33_boxOk 14 ⟨799, 815, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_36 :
    ltS33_boxOk 14 ⟨815, 831, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_37 :
    ltS33_boxOk 14 ⟨831, 847, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_38 :
    ltS33_boxOk 14 ⟨847, 879, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_39 :
    ltS33_boxOk 14 ⟨879, 911, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_40 :
    ltS33_boxOk 14 ⟨911, 943, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_41 :
    ltS33_boxOk 14 ⟨943, 975, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_42 :
    ltS33_boxOk 14 ⟨975, 1007, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_43 :
    ltS33_boxOk 14 ⟨1007, 1039, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_44 :
    ltS33_boxOk 14 ⟨1039, 1071, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_45 :
    ltS33_boxOk 14 ⟨1071, 1103, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_46 :
    ltS33_boxOk 14 ⟨1103, 1135, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_47 :
    ltS33_boxOk 14 ⟨1135, 1167, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_48 :
    ltS33_boxOk 14 ⟨1167, 1199, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_49 :
    ltS33_boxOk 14 ⟨1199, 1263, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_50 :
    ltS33_boxOk 14 ⟨1263, 1327, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_51 :
    ltS33_boxOk 14 ⟨1327, 1391, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_52 :
    ltS33_boxOk 14 ⟨1391, 1455, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_53 :
    ltS33_boxOk 14 ⟨1455, 1519, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_54 :
    ltS33_boxOk 14 ⟨1519, 1583, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_55 :
    ltS33_boxOk 14 ⟨1583, 1647, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_56 :
    ltS33_boxOk 14 ⟨1647, 1711, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_57 :
    ltS33_boxOk 14 ⟨1711, 1775, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_58 :
    ltS33_boxOk 14 ⟨1775, 1839, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_59 :
    ltS33_boxOk 14 ⟨1839, 1903, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_60 :
    ltS33_boxOk 14 ⟨1903, 1967, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_61 :
    ltS33_boxOk 14 ⟨1967, 2095, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_62 :
    ltS33_boxOk 14 ⟨4190, 4399, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp14_63 :
    ltS33_boxOk 14 ⟨4399, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      14 72 1 15 1 ltS33_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp14_63 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp16_0 :
    ltS33_boxOk 16 ⟨544, 545, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_1 :
    ltS33_boxOk 16 ⟨545, 547, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_2 :
    ltS33_boxOk 16 ⟨547, 551, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_3 :
    ltS33_boxOk 16 ⟨551, 555, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_4 :
    ltS33_boxOk 16 ⟨555, 559, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_5 :
    ltS33_boxOk 16 ⟨559, 563, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_6 :
    ltS33_boxOk 16 ⟨563, 571, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_7 :
    ltS33_boxOk 16 ⟨571, 579, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_8 :
    ltS33_boxOk 16 ⟨579, 587, 32, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_9 :
    ltS33_boxOk 16 ⟨587, 595, 32, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_10 :
    ltS33_boxOk 16 ⟨595, 603, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_11 :
    ltS33_boxOk 16 ⟨603, 611, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_12 :
    ltS33_boxOk 16 ⟨611, 619, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_13 :
    ltS33_boxOk 16 ⟨619, 627, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_14 :
    ltS33_boxOk 16 ⟨627, 635, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_15 :
    ltS33_boxOk 16 ⟨635, 643, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_16 :
    ltS33_boxOk 16 ⟨643, 651, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_17 :
    ltS33_boxOk 16 ⟨651, 659, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_18 :
    ltS33_boxOk 16 ⟨659, 667, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_19 :
    ltS33_boxOk 16 ⟨667, 675, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_20 :
    ltS33_boxOk 16 ⟨675, 683, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_21 :
    ltS33_boxOk 16 ⟨683, 691, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_22 :
    ltS33_boxOk 16 ⟨691, 699, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_23 :
    ltS33_boxOk 16 ⟨699, 707, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_24 :
    ltS33_boxOk 16 ⟨707, 723, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_25 :
    ltS33_boxOk 16 ⟨723, 739, 32, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_26 :
    ltS33_boxOk 16 ⟨739, 755, 32, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_27 :
    ltS33_boxOk 16 ⟨755, 771, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_28 :
    ltS33_boxOk 16 ⟨771, 787, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_29 :
    ltS33_boxOk 16 ⟨787, 803, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_30 :
    ltS33_boxOk 16 ⟨803, 819, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_31 :
    ltS33_boxOk 16 ⟨819, 835, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_32 :
    ltS33_boxOk 16 ⟨835, 851, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_33 :
    ltS33_boxOk 16 ⟨851, 867, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_34 :
    ltS33_boxOk 16 ⟨867, 883, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_35 :
    ltS33_boxOk 16 ⟨883, 899, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_36 :
    ltS33_boxOk 16 ⟨899, 915, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_37 :
    ltS33_boxOk 16 ⟨915, 947, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_38 :
    ltS33_boxOk 16 ⟨947, 979, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_39 :
    ltS33_boxOk 16 ⟨979, 1011, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_40 :
    ltS33_boxOk 16 ⟨1011, 1043, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_41 :
    ltS33_boxOk 16 ⟨1043, 1075, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_42 :
    ltS33_boxOk 16 ⟨1075, 1107, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_43 :
    ltS33_boxOk 16 ⟨1107, 1139, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_44 :
    ltS33_boxOk 16 ⟨1139, 1171, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_45 :
    ltS33_boxOk 16 ⟨1171, 1203, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_46 :
    ltS33_boxOk 16 ⟨1203, 1235, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_47 :
    ltS33_boxOk 16 ⟨1235, 1267, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_48 :
    ltS33_boxOk 16 ⟨1267, 1331, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_49 :
    ltS33_boxOk 16 ⟨1331, 1395, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_50 :
    ltS33_boxOk 16 ⟨1395, 1459, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_51 :
    ltS33_boxOk 16 ⟨1459, 1523, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_52 :
    ltS33_boxOk 16 ⟨1523, 1587, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_53 :
    ltS33_boxOk 16 ⟨1587, 1651, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_54 :
    ltS33_boxOk 16 ⟨1651, 1715, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_55 :
    ltS33_boxOk 16 ⟨1715, 1779, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_56 :
    ltS33_boxOk 16 ⟨1779, 1843, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_57 :
    ltS33_boxOk 16 ⟨1843, 1907, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_58 :
    ltS33_boxOk 16 ⟨1907, 1971, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_59 :
    ltS33_boxOk 16 ⟨1971, 2099, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_60 :
    ltS33_boxOk 16 ⟨4198, 4403, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp16_61 :
    ltS33_boxOk 16 ⟨4403, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      16 72 1 17 1 ltS33_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp16_61 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp18_0 :
    ltS33_boxOk 18 ⟨304, 305, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_1 :
    ltS33_boxOk 18 ⟨305, 307, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_2 :
    ltS33_boxOk 18 ⟨307, 309, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_3 :
    ltS33_boxOk 18 ⟨309, 311, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_4 :
    ltS33_boxOk 18 ⟨311, 313, 16, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_5 :
    ltS33_boxOk 18 ⟨313, 317, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_6 :
    ltS33_boxOk 18 ⟨317, 321, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_7 :
    ltS33_boxOk 18 ⟨321, 325, 16, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_8 :
    ltS33_boxOk 18 ⟨325, 329, 16, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_9 :
    ltS33_boxOk 18 ⟨329, 333, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_10 :
    ltS33_boxOk 18 ⟨333, 337, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_11 :
    ltS33_boxOk 18 ⟨337, 341, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_12 :
    ltS33_boxOk 18 ⟨341, 345, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_13 :
    ltS33_boxOk 18 ⟨345, 349, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_14 :
    ltS33_boxOk 18 ⟨349, 353, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_15 :
    ltS33_boxOk 18 ⟨353, 357, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_16 :
    ltS33_boxOk 18 ⟨357, 361, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_17 :
    ltS33_boxOk 18 ⟨361, 365, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_18 :
    ltS33_boxOk 18 ⟨365, 369, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_19 :
    ltS33_boxOk 18 ⟨369, 373, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_20 :
    ltS33_boxOk 18 ⟨373, 381, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_21 :
    ltS33_boxOk 18 ⟨381, 389, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_22 :
    ltS33_boxOk 18 ⟨389, 397, 16, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_23 :
    ltS33_boxOk 18 ⟨397, 405, 16, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_24 :
    ltS33_boxOk 18 ⟨405, 413, 16, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_25 :
    ltS33_boxOk 18 ⟨413, 421, 16, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_26 :
    ltS33_boxOk 18 ⟨421, 429, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_27 :
    ltS33_boxOk 18 ⟨429, 437, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_28 :
    ltS33_boxOk 18 ⟨437, 445, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_29 :
    ltS33_boxOk 18 ⟨445, 453, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_30 :
    ltS33_boxOk 18 ⟨453, 461, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_31 :
    ltS33_boxOk 18 ⟨461, 469, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_32 :
    ltS33_boxOk 18 ⟨469, 477, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_33 :
    ltS33_boxOk 18 ⟨477, 485, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_34 :
    ltS33_boxOk 18 ⟨485, 493, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_35 :
    ltS33_boxOk 18 ⟨493, 509, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_36 :
    ltS33_boxOk 18 ⟨509, 525, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_37 :
    ltS33_boxOk 18 ⟨525, 541, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_38 :
    ltS33_boxOk 18 ⟨541, 557, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_39 :
    ltS33_boxOk 18 ⟨557, 573, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_40 :
    ltS33_boxOk 18 ⟨573, 589, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_41 :
    ltS33_boxOk 18 ⟨589, 605, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_42 :
    ltS33_boxOk 18 ⟨605, 621, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_43 :
    ltS33_boxOk 18 ⟨621, 637, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_44 :
    ltS33_boxOk 18 ⟨637, 653, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_45 :
    ltS33_boxOk 18 ⟨653, 685, 16, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_46 :
    ltS33_boxOk 18 ⟨685, 717, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_47 :
    ltS33_boxOk 18 ⟨717, 749, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_48 :
    ltS33_boxOk 18 ⟨749, 781, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_49 :
    ltS33_boxOk 18 ⟨781, 813, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_50 :
    ltS33_boxOk 18 ⟨813, 845, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_51 :
    ltS33_boxOk 18 ⟨845, 877, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_52 :
    ltS33_boxOk 18 ⟨877, 909, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_53 :
    ltS33_boxOk 18 ⟨909, 941, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_54 :
    ltS33_boxOk 18 ⟨941, 973, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_55 :
    ltS33_boxOk 18 ⟨973, 1005, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_56 :
    ltS33_boxOk 18 ⟨1005, 1069, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_57 :
    ltS33_boxOk 18 ⟨2138, 2221, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp18_58 :
    ltS33_boxOk 18 ⟨2221, 2304, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      18 72 1 19 1 ltS33_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp18_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp20_0 :
    ltS33_boxOk 20 ⟨336, 337, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_1 :
    ltS33_boxOk 20 ⟨337, 339, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_2 :
    ltS33_boxOk 20 ⟨339, 341, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_3 :
    ltS33_boxOk 20 ⟨341, 343, 16, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_4 :
    ltS33_boxOk 20 ⟨343, 347, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_5 :
    ltS33_boxOk 20 ⟨347, 351, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_6 :
    ltS33_boxOk 20 ⟨351, 355, 16, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_7 :
    ltS33_boxOk 20 ⟨355, 359, 16, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_8 :
    ltS33_boxOk 20 ⟨359, 363, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_9 :
    ltS33_boxOk 20 ⟨363, 367, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_10 :
    ltS33_boxOk 20 ⟨367, 371, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_11 :
    ltS33_boxOk 20 ⟨371, 375, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_12 :
    ltS33_boxOk 20 ⟨375, 379, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_13 :
    ltS33_boxOk 20 ⟨379, 383, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_14 :
    ltS33_boxOk 20 ⟨383, 387, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_15 :
    ltS33_boxOk 20 ⟨387, 391, 16, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_16 :
    ltS33_boxOk 20 ⟨391, 395, 16, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_17 :
    ltS33_boxOk 20 ⟨395, 399, 16, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_18 :
    ltS33_boxOk 20 ⟨399, 407, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_19 :
    ltS33_boxOk 20 ⟨407, 415, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_20 :
    ltS33_boxOk 20 ⟨415, 423, 16, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_21 :
    ltS33_boxOk 20 ⟨423, 431, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_22 :
    ltS33_boxOk 20 ⟨431, 439, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_23 :
    ltS33_boxOk 20 ⟨439, 447, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_24 :
    ltS33_boxOk 20 ⟨447, 455, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_25 :
    ltS33_boxOk 20 ⟨455, 463, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_26 :
    ltS33_boxOk 20 ⟨463, 471, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_27 :
    ltS33_boxOk 20 ⟨471, 479, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_28 :
    ltS33_boxOk 20 ⟨479, 487, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_29 :
    ltS33_boxOk 20 ⟨487, 495, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_30 :
    ltS33_boxOk 20 ⟨495, 503, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_31 :
    ltS33_boxOk 20 ⟨503, 511, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_32 :
    ltS33_boxOk 20 ⟨511, 519, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_33 :
    ltS33_boxOk 20 ⟨519, 527, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_34 :
    ltS33_boxOk 20 ⟨527, 543, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_35 :
    ltS33_boxOk 20 ⟨543, 559, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_36 :
    ltS33_boxOk 20 ⟨559, 575, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_37 :
    ltS33_boxOk 20 ⟨575, 591, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_38 :
    ltS33_boxOk 20 ⟨591, 607, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_39 :
    ltS33_boxOk 20 ⟨607, 623, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_40 :
    ltS33_boxOk 20 ⟨623, 639, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_41 :
    ltS33_boxOk 20 ⟨639, 655, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_42 :
    ltS33_boxOk 20 ⟨655, 671, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_43 :
    ltS33_boxOk 20 ⟨671, 687, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_44 :
    ltS33_boxOk 20 ⟨687, 719, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_45 :
    ltS33_boxOk 20 ⟨719, 751, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_46 :
    ltS33_boxOk 20 ⟨751, 783, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_47 :
    ltS33_boxOk 20 ⟨783, 815, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_48 :
    ltS33_boxOk 20 ⟨815, 847, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_49 :
    ltS33_boxOk 20 ⟨847, 879, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_50 :
    ltS33_boxOk 20 ⟨879, 911, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_51 :
    ltS33_boxOk 20 ⟨911, 943, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_52 :
    ltS33_boxOk 20 ⟨943, 975, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_53 :
    ltS33_boxOk 20 ⟨975, 1007, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_54 :
    ltS33_boxOk 20 ⟨1007, 1039, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_55 :
    ltS33_boxOk 20 ⟨1039, 1103, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp20_56 :
    ltS33_boxOk 20 ⟨1103, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      20 72 1 21 1 ltS33_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp20_56 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
