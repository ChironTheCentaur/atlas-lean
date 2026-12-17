/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 6 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..28]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp24_0 :
    ltS32_boxOk 24 ⟨400, 401, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_1 :
    ltS32_boxOk 24 ⟨401, 403, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_2 :
    ltS32_boxOk 24 ⟨403, 405, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_3 :
    ltS32_boxOk 24 ⟨405, 407, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_4 :
    ltS32_boxOk 24 ⟨407, 411, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_5 :
    ltS32_boxOk 24 ⟨411, 415, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_6 :
    ltS32_boxOk 24 ⟨415, 419, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_7 :
    ltS32_boxOk 24 ⟨419, 423, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_8 :
    ltS32_boxOk 24 ⟨423, 427, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_9 :
    ltS32_boxOk 24 ⟨427, 431, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_10 :
    ltS32_boxOk 24 ⟨431, 435, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_11 :
    ltS32_boxOk 24 ⟨435, 439, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_12 :
    ltS32_boxOk 24 ⟨439, 443, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_13 :
    ltS32_boxOk 24 ⟨443, 447, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_14 :
    ltS32_boxOk 24 ⟨447, 455, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_15 :
    ltS32_boxOk 24 ⟨455, 463, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_16 :
    ltS32_boxOk 24 ⟨463, 471, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_17 :
    ltS32_boxOk 24 ⟨471, 479, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_18 :
    ltS32_boxOk 24 ⟨479, 487, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_19 :
    ltS32_boxOk 24 ⟨487, 495, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_20 :
    ltS32_boxOk 24 ⟨495, 503, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_21 :
    ltS32_boxOk 24 ⟨503, 511, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_22 :
    ltS32_boxOk 24 ⟨511, 519, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_23 :
    ltS32_boxOk 24 ⟨519, 527, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_24 :
    ltS32_boxOk 24 ⟨527, 535, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_25 :
    ltS32_boxOk 24 ⟨535, 543, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_26 :
    ltS32_boxOk 24 ⟨543, 551, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_27 :
    ltS32_boxOk 24 ⟨551, 559, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_28 :
    ltS32_boxOk 24 ⟨559, 567, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_29 :
    ltS32_boxOk 24 ⟨567, 575, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_30 :
    ltS32_boxOk 24 ⟨575, 583, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_31 :
    ltS32_boxOk 24 ⟨583, 591, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_32 :
    ltS32_boxOk 24 ⟨591, 607, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_33 :
    ltS32_boxOk 24 ⟨607, 623, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_34 :
    ltS32_boxOk 24 ⟨623, 639, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_35 :
    ltS32_boxOk 24 ⟨639, 655, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_36 :
    ltS32_boxOk 24 ⟨655, 671, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_37 :
    ltS32_boxOk 24 ⟨671, 687, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_38 :
    ltS32_boxOk 24 ⟨687, 703, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_39 :
    ltS32_boxOk 24 ⟨703, 719, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_40 :
    ltS32_boxOk 24 ⟨719, 735, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_41 :
    ltS32_boxOk 24 ⟨735, 751, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_42 :
    ltS32_boxOk 24 ⟨751, 783, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_43 :
    ltS32_boxOk 24 ⟨783, 815, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_44 :
    ltS32_boxOk 24 ⟨815, 847, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_45 :
    ltS32_boxOk 24 ⟨847, 879, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_46 :
    ltS32_boxOk 24 ⟨879, 911, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_47 :
    ltS32_boxOk 24 ⟨911, 943, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_48 :
    ltS32_boxOk 24 ⟨943, 975, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_49 :
    ltS32_boxOk 24 ⟨975, 1007, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_50 :
    ltS32_boxOk 24 ⟨1007, 1039, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_51 :
    ltS32_boxOk 24 ⟨1039, 1071, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_52 :
    ltS32_boxOk 24 ⟨1071, 1103, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp24_53 :
    ltS32_boxOk 24 ⟨1103, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      24 72 1 25 1 ltS32_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp24_53 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp26_0 :
    ltS32_boxOk 26 ⟨432, 433, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_1 :
    ltS32_boxOk 26 ⟨433, 435, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_2 :
    ltS32_boxOk 26 ⟨435, 437, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_3 :
    ltS32_boxOk 26 ⟨437, 441, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_4 :
    ltS32_boxOk 26 ⟨441, 445, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_5 :
    ltS32_boxOk 26 ⟨445, 449, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_6 :
    ltS32_boxOk 26 ⟨449, 453, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_7 :
    ltS32_boxOk 26 ⟨453, 457, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_8 :
    ltS32_boxOk 26 ⟨457, 461, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_9 :
    ltS32_boxOk 26 ⟨461, 465, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_10 :
    ltS32_boxOk 26 ⟨465, 469, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_11 :
    ltS32_boxOk 26 ⟨469, 473, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_12 :
    ltS32_boxOk 26 ⟨473, 477, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_13 :
    ltS32_boxOk 26 ⟨477, 485, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_14 :
    ltS32_boxOk 26 ⟨485, 493, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_15 :
    ltS32_boxOk 26 ⟨493, 501, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_16 :
    ltS32_boxOk 26 ⟨501, 509, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_17 :
    ltS32_boxOk 26 ⟨509, 517, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_18 :
    ltS32_boxOk 26 ⟨517, 525, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_19 :
    ltS32_boxOk 26 ⟨525, 533, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_20 :
    ltS32_boxOk 26 ⟨533, 541, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_21 :
    ltS32_boxOk 26 ⟨541, 549, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_22 :
    ltS32_boxOk 26 ⟨549, 557, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_23 :
    ltS32_boxOk 26 ⟨557, 565, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_24 :
    ltS32_boxOk 26 ⟨565, 573, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_25 :
    ltS32_boxOk 26 ⟨573, 581, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_26 :
    ltS32_boxOk 26 ⟨581, 589, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_27 :
    ltS32_boxOk 26 ⟨589, 597, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_28 :
    ltS32_boxOk 26 ⟨597, 605, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_29 :
    ltS32_boxOk 26 ⟨605, 613, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_30 :
    ltS32_boxOk 26 ⟨613, 621, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_31 :
    ltS32_boxOk 26 ⟨621, 629, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_32 :
    ltS32_boxOk 26 ⟨629, 645, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_33 :
    ltS32_boxOk 26 ⟨645, 661, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_34 :
    ltS32_boxOk 26 ⟨661, 677, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_35 :
    ltS32_boxOk 26 ⟨677, 693, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_36 :
    ltS32_boxOk 26 ⟨693, 709, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_37 :
    ltS32_boxOk 26 ⟨709, 725, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_38 :
    ltS32_boxOk 26 ⟨725, 741, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_39 :
    ltS32_boxOk 26 ⟨741, 757, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_40 :
    ltS32_boxOk 26 ⟨757, 773, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_41 :
    ltS32_boxOk 26 ⟨773, 789, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_42 :
    ltS32_boxOk 26 ⟨789, 821, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_43 :
    ltS32_boxOk 26 ⟨821, 853, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_44 :
    ltS32_boxOk 26 ⟨853, 885, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_45 :
    ltS32_boxOk 26 ⟨885, 917, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_46 :
    ltS32_boxOk 26 ⟨917, 949, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_47 :
    ltS32_boxOk 26 ⟨949, 981, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_48 :
    ltS32_boxOk 26 ⟨981, 1013, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_49 :
    ltS32_boxOk 26 ⟨1013, 1045, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_50 :
    ltS32_boxOk 26 ⟨1045, 1077, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_51 :
    ltS32_boxOk 26 ⟨1077, 1109, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp26_52 :
    ltS32_boxOk 26 ⟨1109, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      26 72 1 27 1 ltS32_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp26_52 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp28_0 :
    ltS32_boxOk 28 ⟨464, 465, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_1 :
    ltS32_boxOk 28 ⟨465, 467, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_2 :
    ltS32_boxOk 28 ⟨467, 469, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_3 :
    ltS32_boxOk 28 ⟨469, 473, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_4 :
    ltS32_boxOk 28 ⟨473, 477, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_5 :
    ltS32_boxOk 28 ⟨477, 481, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_6 :
    ltS32_boxOk 28 ⟨481, 485, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_7 :
    ltS32_boxOk 28 ⟨485, 489, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_8 :
    ltS32_boxOk 28 ⟨489, 493, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_9 :
    ltS32_boxOk 28 ⟨493, 497, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_10 :
    ltS32_boxOk 28 ⟨497, 501, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_11 :
    ltS32_boxOk 28 ⟨501, 505, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_12 :
    ltS32_boxOk 28 ⟨505, 513, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_13 :
    ltS32_boxOk 28 ⟨513, 521, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_14 :
    ltS32_boxOk 28 ⟨521, 529, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_15 :
    ltS32_boxOk 28 ⟨529, 537, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_16 :
    ltS32_boxOk 28 ⟨537, 545, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_17 :
    ltS32_boxOk 28 ⟨545, 553, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_18 :
    ltS32_boxOk 28 ⟨553, 561, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_19 :
    ltS32_boxOk 28 ⟨561, 569, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_20 :
    ltS32_boxOk 28 ⟨569, 577, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_21 :
    ltS32_boxOk 28 ⟨577, 585, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_22 :
    ltS32_boxOk 28 ⟨585, 593, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_23 :
    ltS32_boxOk 28 ⟨593, 601, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_24 :
    ltS32_boxOk 28 ⟨601, 609, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_25 :
    ltS32_boxOk 28 ⟨609, 617, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_26 :
    ltS32_boxOk 28 ⟨617, 625, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_27 :
    ltS32_boxOk 28 ⟨625, 633, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_28 :
    ltS32_boxOk 28 ⟨633, 641, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_29 :
    ltS32_boxOk 28 ⟨641, 649, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_30 :
    ltS32_boxOk 28 ⟨649, 657, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_31 :
    ltS32_boxOk 28 ⟨657, 673, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_32 :
    ltS32_boxOk 28 ⟨673, 689, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_33 :
    ltS32_boxOk 28 ⟨689, 705, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_34 :
    ltS32_boxOk 28 ⟨705, 721, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_35 :
    ltS32_boxOk 28 ⟨721, 737, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_36 :
    ltS32_boxOk 28 ⟨737, 753, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_37 :
    ltS32_boxOk 28 ⟨753, 769, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_38 :
    ltS32_boxOk 28 ⟨769, 785, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_39 :
    ltS32_boxOk 28 ⟨785, 801, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_40 :
    ltS32_boxOk 28 ⟨801, 817, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_41 :
    ltS32_boxOk 28 ⟨817, 849, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_42 :
    ltS32_boxOk 28 ⟨849, 881, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_43 :
    ltS32_boxOk 28 ⟨881, 913, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_44 :
    ltS32_boxOk 28 ⟨913, 945, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_45 :
    ltS32_boxOk 28 ⟨945, 977, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_46 :
    ltS32_boxOk 28 ⟨977, 1009, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_47 :
    ltS32_boxOk 28 ⟨1009, 1041, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_48 :
    ltS32_boxOk 28 ⟨1041, 1073, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_49 :
    ltS32_boxOk 28 ⟨1073, 1105, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp28_50 :
    ltS32_boxOk 28 ⟨1105, 1152, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      28 72 1 29 1 ltS32_sp28_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp28_50 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
