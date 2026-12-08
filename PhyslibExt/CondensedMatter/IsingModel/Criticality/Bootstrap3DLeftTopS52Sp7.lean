/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52Core

/-!
# Single Spin Chunk 7 for `[0.5130, 0.5135] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `ltS52` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS52_sp16_0 :
    ltS52_boxOk 16 ⟨544, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_1 :
    ltS52_boxOk 16 ⟨545, 547, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_2 :
    ltS52_boxOk 16 ⟨547, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_3 :
    ltS52_boxOk 16 ⟨549, 551, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_4 :
    ltS52_boxOk 16 ⟨551, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_5 :
    ltS52_boxOk 16 ⟨553, 555, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_6 :
    ltS52_boxOk 16 ⟨555, 557, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_7 :
    ltS52_boxOk 16 ⟨557, 559, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_8 :
    ltS52_boxOk 16 ⟨559, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_9 :
    ltS52_boxOk 16 ⟨561, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_10 :
    ltS52_boxOk 16 ⟨563, 565, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_11 :
    ltS52_boxOk 16 ⟨565, 567, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_12 :
    ltS52_boxOk 16 ⟨567, 569, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_13 :
    ltS52_boxOk 16 ⟨569, 571, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_14 :
    ltS52_boxOk 16 ⟨571, 575, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_15 :
    ltS52_boxOk 16 ⟨575, 579, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_16 :
    ltS52_boxOk 16 ⟨579, 583, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_17 :
    ltS52_boxOk 16 ⟨583, 587, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_18 :
    ltS52_boxOk 16 ⟨587, 591, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_19 :
    ltS52_boxOk 16 ⟨591, 595, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_20 :
    ltS52_boxOk 16 ⟨595, 599, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_21 :
    ltS52_boxOk 16 ⟨599, 603, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_22 :
    ltS52_boxOk 16 ⟨603, 607, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_23 :
    ltS52_boxOk 16 ⟨607, 611, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_24 :
    ltS52_boxOk 16 ⟨611, 615, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_25 :
    ltS52_boxOk 16 ⟨615, 619, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_26 :
    ltS52_boxOk 16 ⟨619, 623, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_27 :
    ltS52_boxOk 16 ⟨623, 627, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_28 :
    ltS52_boxOk 16 ⟨627, 635, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_29 :
    ltS52_boxOk 16 ⟨635, 643, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_30 :
    ltS52_boxOk 16 ⟨643, 651, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_31 :
    ltS52_boxOk 16 ⟨651, 659, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_32 :
    ltS52_boxOk 16 ⟨659, 667, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_33 :
    ltS52_boxOk 16 ⟨667, 675, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_34 :
    ltS52_boxOk 16 ⟨675, 683, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_35 :
    ltS52_boxOk 16 ⟨683, 691, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_36 :
    ltS52_boxOk 16 ⟨691, 699, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_37 :
    ltS52_boxOk 16 ⟨699, 707, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_38 :
    ltS52_boxOk 16 ⟨707, 715, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_39 :
    ltS52_boxOk 16 ⟨715, 723, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_40 :
    ltS52_boxOk 16 ⟨723, 739, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_41 :
    ltS52_boxOk 16 ⟨739, 755, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_42 :
    ltS52_boxOk 16 ⟨755, 771, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_43 :
    ltS52_boxOk 16 ⟨771, 787, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_44 :
    ltS52_boxOk 16 ⟨787, 803, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_45 :
    ltS52_boxOk 16 ⟨803, 819, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_46 :
    ltS52_boxOk 16 ⟨819, 835, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_47 :
    ltS52_boxOk 16 ⟨835, 851, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_48 :
    ltS52_boxOk 16 ⟨851, 867, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_49 :
    ltS52_boxOk 16 ⟨867, 883, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_50 :
    ltS52_boxOk 16 ⟨883, 899, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_51 :
    ltS52_boxOk 16 ⟨899, 931, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_52 :
    ltS52_boxOk 16 ⟨931, 963, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_53 :
    ltS52_boxOk 16 ⟨963, 995, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_54 :
    ltS52_boxOk 16 ⟨995, 1027, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_55 :
    ltS52_boxOk 16 ⟨1027, 1059, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_56 :
    ltS52_boxOk 16 ⟨1059, 1091, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_57 :
    ltS52_boxOk 16 ⟨1091, 1123, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_58 :
    ltS52_boxOk 16 ⟨1123, 1155, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_59 :
    ltS52_boxOk 16 ⟨1155, 1187, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_60 :
    ltS52_boxOk 16 ⟨1187, 1219, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_61 :
    ltS52_boxOk 16 ⟨1219, 1283, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_62 :
    ltS52_boxOk 16 ⟨1283, 1347, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_63 :
    ltS52_boxOk 16 ⟨1347, 1411, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_64 :
    ltS52_boxOk 16 ⟨1411, 1475, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_65 :
    ltS52_boxOk 16 ⟨1475, 1539, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_66 :
    ltS52_boxOk 16 ⟨1539, 1603, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_67 :
    ltS52_boxOk 16 ⟨1603, 1667, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_68 :
    ltS52_boxOk 16 ⟨1667, 1731, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_69 :
    ltS52_boxOk 16 ⟨1731, 1795, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_70 :
    ltS52_boxOk 16 ⟨3590, 3715, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp16_71 :
    ltS52_boxOk 16 ⟨3715, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS52_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      16 60 1 17 1 ltS52_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp16_71 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS52_sp18_0 :
    ltS52_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_1 :
    ltS52_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_2 :
    ltS52_boxOk 18 ⟨306, 307, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_3 :
    ltS52_boxOk 18 ⟨307, 308, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_4 :
    ltS52_boxOk 18 ⟨308, 309, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_5 :
    ltS52_boxOk 18 ⟨309, 310, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_6 :
    ltS52_boxOk 18 ⟨310, 311, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_7 :
    ltS52_boxOk 18 ⟨311, 313, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_8 :
    ltS52_boxOk 18 ⟨313, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_9 :
    ltS52_boxOk 18 ⟨315, 317, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_10 :
    ltS52_boxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_11 :
    ltS52_boxOk 18 ⟨319, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_12 :
    ltS52_boxOk 18 ⟨321, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_13 :
    ltS52_boxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_14 :
    ltS52_boxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_15 :
    ltS52_boxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_16 :
    ltS52_boxOk 18 ⟨329, 331, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_17 :
    ltS52_boxOk 18 ⟨331, 333, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_18 :
    ltS52_boxOk 18 ⟨333, 335, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_19 :
    ltS52_boxOk 18 ⟨335, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_20 :
    ltS52_boxOk 18 ⟨337, 341, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_21 :
    ltS52_boxOk 18 ⟨341, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_22 :
    ltS52_boxOk 18 ⟨345, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_23 :
    ltS52_boxOk 18 ⟨349, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_24 :
    ltS52_boxOk 18 ⟨353, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_25 :
    ltS52_boxOk 18 ⟨357, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_26 :
    ltS52_boxOk 18 ⟨361, 365, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_27 :
    ltS52_boxOk 18 ⟨365, 369, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_28 :
    ltS52_boxOk 18 ⟨369, 373, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_29 :
    ltS52_boxOk 18 ⟨373, 377, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_30 :
    ltS52_boxOk 18 ⟨377, 381, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_31 :
    ltS52_boxOk 18 ⟨381, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_32 :
    ltS52_boxOk 18 ⟨385, 393, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_33 :
    ltS52_boxOk 18 ⟨393, 401, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_34 :
    ltS52_boxOk 18 ⟨401, 409, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_35 :
    ltS52_boxOk 18 ⟨409, 417, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_36 :
    ltS52_boxOk 18 ⟨417, 425, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_37 :
    ltS52_boxOk 18 ⟨425, 433, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_38 :
    ltS52_boxOk 18 ⟨433, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_39 :
    ltS52_boxOk 18 ⟨441, 449, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_40 :
    ltS52_boxOk 18 ⟨449, 457, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_41 :
    ltS52_boxOk 18 ⟨457, 465, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_42 :
    ltS52_boxOk 18 ⟨465, 473, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_43 :
    ltS52_boxOk 18 ⟨473, 489, 16, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_44 :
    ltS52_boxOk 18 ⟨489, 505, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_45 :
    ltS52_boxOk 18 ⟨505, 521, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_46 :
    ltS52_boxOk 18 ⟨521, 537, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_47 :
    ltS52_boxOk 18 ⟨537, 553, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_48 :
    ltS52_boxOk 18 ⟨553, 569, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_49 :
    ltS52_boxOk 18 ⟨569, 585, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_50 :
    ltS52_boxOk 18 ⟨585, 601, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_51 :
    ltS52_boxOk 18 ⟨601, 617, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_52 :
    ltS52_boxOk 18 ⟨617, 633, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_53 :
    ltS52_boxOk 18 ⟨633, 665, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_54 :
    ltS52_boxOk 18 ⟨665, 697, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_55 :
    ltS52_boxOk 18 ⟨697, 729, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_56 :
    ltS52_boxOk 18 ⟨729, 761, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_57 :
    ltS52_boxOk 18 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_58 :
    ltS52_boxOk 18 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_59 :
    ltS52_boxOk 18 ⟨825, 857, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_60 :
    ltS52_boxOk 18 ⟨857, 889, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_61 :
    ltS52_boxOk 18 ⟨889, 921, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp18_62 :
    ltS52_boxOk 18 ⟨921, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS52_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      18 60 1 19 1 ltS52_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp18_62 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
