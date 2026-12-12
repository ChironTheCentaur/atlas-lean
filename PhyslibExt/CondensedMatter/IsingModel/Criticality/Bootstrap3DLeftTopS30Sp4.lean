/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 4 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..14]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp12_0 :
    ltS30_boxOk 12 ⟨416, 417, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_1 :
    ltS30_boxOk 12 ⟨417, 419, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_2 :
    ltS30_boxOk 12 ⟨419, 421, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_3 :
    ltS30_boxOk 12 ⟨421, 425, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_4 :
    ltS30_boxOk 12 ⟨425, 429, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_5 :
    ltS30_boxOk 12 ⟨429, 433, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_6 :
    ltS30_boxOk 12 ⟨433, 437, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_7 :
    ltS30_boxOk 12 ⟨437, 441, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_8 :
    ltS30_boxOk 12 ⟨441, 445, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_9 :
    ltS30_boxOk 12 ⟨445, 453, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_10 :
    ltS30_boxOk 12 ⟨453, 461, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_11 :
    ltS30_boxOk 12 ⟨461, 469, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_12 :
    ltS30_boxOk 12 ⟨469, 477, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_13 :
    ltS30_boxOk 12 ⟨477, 485, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_14 :
    ltS30_boxOk 12 ⟨485, 493, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_15 :
    ltS30_boxOk 12 ⟨493, 501, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_16 :
    ltS30_boxOk 12 ⟨501, 509, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_17 :
    ltS30_boxOk 12 ⟨509, 517, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_18 :
    ltS30_boxOk 12 ⟨517, 525, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_19 :
    ltS30_boxOk 12 ⟨525, 533, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_20 :
    ltS30_boxOk 12 ⟨533, 541, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_21 :
    ltS30_boxOk 12 ⟨541, 549, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_22 :
    ltS30_boxOk 12 ⟨549, 557, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_23 :
    ltS30_boxOk 12 ⟨557, 565, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_24 :
    ltS30_boxOk 12 ⟨565, 573, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_25 :
    ltS30_boxOk 12 ⟨573, 581, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_26 :
    ltS30_boxOk 12 ⟨581, 589, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_27 :
    ltS30_boxOk 12 ⟨589, 597, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_28 :
    ltS30_boxOk 12 ⟨597, 605, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_29 :
    ltS30_boxOk 12 ⟨605, 621, 32, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_30 :
    ltS30_boxOk 12 ⟨621, 637, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_31 :
    ltS30_boxOk 12 ⟨637, 653, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_32 :
    ltS30_boxOk 12 ⟨653, 669, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_33 :
    ltS30_boxOk 12 ⟨669, 685, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_34 :
    ltS30_boxOk 12 ⟨685, 701, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_35 :
    ltS30_boxOk 12 ⟨701, 717, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_36 :
    ltS30_boxOk 12 ⟨717, 733, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_37 :
    ltS30_boxOk 12 ⟨733, 749, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_38 :
    ltS30_boxOk 12 ⟨749, 765, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_39 :
    ltS30_boxOk 12 ⟨765, 781, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_40 :
    ltS30_boxOk 12 ⟨781, 797, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_41 :
    ltS30_boxOk 12 ⟨797, 829, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_42 :
    ltS30_boxOk 12 ⟨829, 861, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_43 :
    ltS30_boxOk 12 ⟨861, 893, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_44 :
    ltS30_boxOk 12 ⟨893, 925, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_45 :
    ltS30_boxOk 12 ⟨925, 957, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_46 :
    ltS30_boxOk 12 ⟨957, 989, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_47 :
    ltS30_boxOk 12 ⟨989, 1021, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_48 :
    ltS30_boxOk 12 ⟨1021, 1053, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_49 :
    ltS30_boxOk 12 ⟨1053, 1085, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_50 :
    ltS30_boxOk 12 ⟨1085, 1117, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_51 :
    ltS30_boxOk 12 ⟨1117, 1149, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_52 :
    ltS30_boxOk 12 ⟨1149, 1213, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_53 :
    ltS30_boxOk 12 ⟨1213, 1277, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_54 :
    ltS30_boxOk 12 ⟨1277, 1341, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_55 :
    ltS30_boxOk 12 ⟨1341, 1405, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_56 :
    ltS30_boxOk 12 ⟨1405, 1469, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_57 :
    ltS30_boxOk 12 ⟨1469, 1533, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_58 :
    ltS30_boxOk 12 ⟨1533, 1597, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_59 :
    ltS30_boxOk 12 ⟨1597, 1661, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_60 :
    ltS30_boxOk 12 ⟨1661, 1725, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_61 :
    ltS30_boxOk 12 ⟨1725, 1789, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_62 :
    ltS30_boxOk 12 ⟨1789, 1853, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_63 :
    ltS30_boxOk 12 ⟨1853, 1917, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_64 :
    ltS30_boxOk 12 ⟨1917, 2045, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_65 :
    ltS30_boxOk 12 ⟨2045, 2173, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp12_66 :
    ltS30_boxOk 12 ⟨2173, 2304, 32, 3, 3, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      12 72 1 13 1 ltS30_sp12_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp12_66 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS30_sp14_0 :
    ltS30_boxOk 14 ⟨480, 481, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_1 :
    ltS30_boxOk 14 ⟨481, 483, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_2 :
    ltS30_boxOk 14 ⟨483, 487, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_3 :
    ltS30_boxOk 14 ⟨487, 491, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_4 :
    ltS30_boxOk 14 ⟨491, 495, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_5 :
    ltS30_boxOk 14 ⟨495, 499, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_6 :
    ltS30_boxOk 14 ⟨499, 503, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_7 :
    ltS30_boxOk 14 ⟨503, 511, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_8 :
    ltS30_boxOk 14 ⟨511, 519, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_9 :
    ltS30_boxOk 14 ⟨519, 527, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_10 :
    ltS30_boxOk 14 ⟨527, 535, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_11 :
    ltS30_boxOk 14 ⟨535, 543, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_12 :
    ltS30_boxOk 14 ⟨543, 551, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_13 :
    ltS30_boxOk 14 ⟨551, 559, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_14 :
    ltS30_boxOk 14 ⟨559, 567, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_15 :
    ltS30_boxOk 14 ⟨567, 575, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_16 :
    ltS30_boxOk 14 ⟨575, 583, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_17 :
    ltS30_boxOk 14 ⟨583, 591, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_18 :
    ltS30_boxOk 14 ⟨591, 599, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_19 :
    ltS30_boxOk 14 ⟨599, 607, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_20 :
    ltS30_boxOk 14 ⟨607, 615, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_21 :
    ltS30_boxOk 14 ⟨615, 623, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_22 :
    ltS30_boxOk 14 ⟨623, 631, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_23 :
    ltS30_boxOk 14 ⟨631, 639, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_24 :
    ltS30_boxOk 14 ⟨639, 647, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_25 :
    ltS30_boxOk 14 ⟨647, 655, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_26 :
    ltS30_boxOk 14 ⟨655, 671, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_27 :
    ltS30_boxOk 14 ⟨671, 687, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_28 :
    ltS30_boxOk 14 ⟨687, 703, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_29 :
    ltS30_boxOk 14 ⟨703, 719, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_30 :
    ltS30_boxOk 14 ⟨719, 735, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_31 :
    ltS30_boxOk 14 ⟨735, 751, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_32 :
    ltS30_boxOk 14 ⟨751, 767, 32, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_33 :
    ltS30_boxOk 14 ⟨767, 783, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_34 :
    ltS30_boxOk 14 ⟨783, 799, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_35 :
    ltS30_boxOk 14 ⟨799, 815, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_36 :
    ltS30_boxOk 14 ⟨815, 831, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_37 :
    ltS30_boxOk 14 ⟨831, 847, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_38 :
    ltS30_boxOk 14 ⟨847, 879, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_39 :
    ltS30_boxOk 14 ⟨879, 911, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_40 :
    ltS30_boxOk 14 ⟨911, 943, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_41 :
    ltS30_boxOk 14 ⟨943, 975, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_42 :
    ltS30_boxOk 14 ⟨975, 1007, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_43 :
    ltS30_boxOk 14 ⟨1007, 1039, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_44 :
    ltS30_boxOk 14 ⟨1039, 1071, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_45 :
    ltS30_boxOk 14 ⟨1071, 1103, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_46 :
    ltS30_boxOk 14 ⟨1103, 1135, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_47 :
    ltS30_boxOk 14 ⟨1135, 1167, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_48 :
    ltS30_boxOk 14 ⟨1167, 1199, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_49 :
    ltS30_boxOk 14 ⟨1199, 1263, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_50 :
    ltS30_boxOk 14 ⟨1263, 1327, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_51 :
    ltS30_boxOk 14 ⟨1327, 1391, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_52 :
    ltS30_boxOk 14 ⟨1391, 1455, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_53 :
    ltS30_boxOk 14 ⟨1455, 1519, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_54 :
    ltS30_boxOk 14 ⟨1519, 1583, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_55 :
    ltS30_boxOk 14 ⟨1583, 1647, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_56 :
    ltS30_boxOk 14 ⟨1647, 1711, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_57 :
    ltS30_boxOk 14 ⟨1711, 1775, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_58 :
    ltS30_boxOk 14 ⟨1775, 1839, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_59 :
    ltS30_boxOk 14 ⟨1839, 1903, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_60 :
    ltS30_boxOk 14 ⟨1903, 1967, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_61 :
    ltS30_boxOk 14 ⟨1967, 2095, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_62 :
    ltS30_boxOk 14 ⟨4190, 4399, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp14_63 :
    ltS30_boxOk 14 ⟨4399, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS30_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      14 72 1 15 1 ltS30_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp14_63 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
