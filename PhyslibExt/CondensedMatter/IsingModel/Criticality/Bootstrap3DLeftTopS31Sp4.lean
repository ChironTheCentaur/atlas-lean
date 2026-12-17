/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 4 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..16]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp12_0 :
    ltS31_boxOk 12 ⟨416, 417, 32, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_1 :
    ltS31_boxOk 12 ⟨417, 419, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_2 :
    ltS31_boxOk 12 ⟨419, 421, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_3 :
    ltS31_boxOk 12 ⟨421, 425, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_4 :
    ltS31_boxOk 12 ⟨425, 429, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_5 :
    ltS31_boxOk 12 ⟨429, 433, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_6 :
    ltS31_boxOk 12 ⟨433, 437, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_7 :
    ltS31_boxOk 12 ⟨437, 441, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_8 :
    ltS31_boxOk 12 ⟨441, 445, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_9 :
    ltS31_boxOk 12 ⟨445, 453, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_10 :
    ltS31_boxOk 12 ⟨453, 461, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_11 :
    ltS31_boxOk 12 ⟨461, 469, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_12 :
    ltS31_boxOk 12 ⟨469, 477, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_13 :
    ltS31_boxOk 12 ⟨477, 485, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_14 :
    ltS31_boxOk 12 ⟨485, 493, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_15 :
    ltS31_boxOk 12 ⟨493, 501, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_16 :
    ltS31_boxOk 12 ⟨501, 509, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_17 :
    ltS31_boxOk 12 ⟨509, 517, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_18 :
    ltS31_boxOk 12 ⟨517, 525, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_19 :
    ltS31_boxOk 12 ⟨525, 533, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_20 :
    ltS31_boxOk 12 ⟨533, 541, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_21 :
    ltS31_boxOk 12 ⟨541, 549, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_22 :
    ltS31_boxOk 12 ⟨549, 557, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_23 :
    ltS31_boxOk 12 ⟨557, 565, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_24 :
    ltS31_boxOk 12 ⟨565, 573, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_25 :
    ltS31_boxOk 12 ⟨573, 581, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_26 :
    ltS31_boxOk 12 ⟨581, 589, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_27 :
    ltS31_boxOk 12 ⟨589, 597, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_28 :
    ltS31_boxOk 12 ⟨597, 605, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_29 :
    ltS31_boxOk 12 ⟨605, 621, 32, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_30 :
    ltS31_boxOk 12 ⟨621, 637, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_31 :
    ltS31_boxOk 12 ⟨637, 653, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_32 :
    ltS31_boxOk 12 ⟨653, 669, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_33 :
    ltS31_boxOk 12 ⟨669, 685, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_34 :
    ltS31_boxOk 12 ⟨685, 701, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_35 :
    ltS31_boxOk 12 ⟨701, 717, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_36 :
    ltS31_boxOk 12 ⟨717, 733, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_37 :
    ltS31_boxOk 12 ⟨733, 749, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_38 :
    ltS31_boxOk 12 ⟨749, 765, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_39 :
    ltS31_boxOk 12 ⟨765, 781, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_40 :
    ltS31_boxOk 12 ⟨781, 797, 32, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_41 :
    ltS31_boxOk 12 ⟨797, 829, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_42 :
    ltS31_boxOk 12 ⟨829, 861, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_43 :
    ltS31_boxOk 12 ⟨861, 893, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_44 :
    ltS31_boxOk 12 ⟨893, 925, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_45 :
    ltS31_boxOk 12 ⟨925, 957, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_46 :
    ltS31_boxOk 12 ⟨957, 989, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_47 :
    ltS31_boxOk 12 ⟨989, 1021, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_48 :
    ltS31_boxOk 12 ⟨1021, 1053, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_49 :
    ltS31_boxOk 12 ⟨1053, 1085, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_50 :
    ltS31_boxOk 12 ⟨1085, 1117, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_51 :
    ltS31_boxOk 12 ⟨1117, 1149, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_52 :
    ltS31_boxOk 12 ⟨1149, 1213, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_53 :
    ltS31_boxOk 12 ⟨1213, 1277, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_54 :
    ltS31_boxOk 12 ⟨1277, 1341, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_55 :
    ltS31_boxOk 12 ⟨1341, 1405, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_56 :
    ltS31_boxOk 12 ⟨1405, 1469, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_57 :
    ltS31_boxOk 12 ⟨1469, 1533, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_58 :
    ltS31_boxOk 12 ⟨1533, 1597, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_59 :
    ltS31_boxOk 12 ⟨1597, 1661, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_60 :
    ltS31_boxOk 12 ⟨1661, 1725, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_61 :
    ltS31_boxOk 12 ⟨1725, 1789, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_62 :
    ltS31_boxOk 12 ⟨1789, 1853, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_63 :
    ltS31_boxOk 12 ⟨1853, 1917, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_64 :
    ltS31_boxOk 12 ⟨1917, 2045, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_65 :
    ltS31_boxOk 12 ⟨2045, 2173, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp12_66 :
    ltS31_boxOk 12 ⟨2173, 2304, 32, 3, 3, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      12 72 1 13 1 ltS31_sp12_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp12_66 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp14_0 :
    ltS31_boxOk 14 ⟨480, 481, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_1 :
    ltS31_boxOk 14 ⟨481, 483, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_2 :
    ltS31_boxOk 14 ⟨483, 487, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_3 :
    ltS31_boxOk 14 ⟨487, 491, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_4 :
    ltS31_boxOk 14 ⟨491, 495, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_5 :
    ltS31_boxOk 14 ⟨495, 499, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_6 :
    ltS31_boxOk 14 ⟨499, 503, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_7 :
    ltS31_boxOk 14 ⟨503, 511, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_8 :
    ltS31_boxOk 14 ⟨511, 519, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_9 :
    ltS31_boxOk 14 ⟨519, 527, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_10 :
    ltS31_boxOk 14 ⟨527, 535, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_11 :
    ltS31_boxOk 14 ⟨535, 543, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_12 :
    ltS31_boxOk 14 ⟨543, 551, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_13 :
    ltS31_boxOk 14 ⟨551, 559, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_14 :
    ltS31_boxOk 14 ⟨559, 567, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_15 :
    ltS31_boxOk 14 ⟨567, 575, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_16 :
    ltS31_boxOk 14 ⟨575, 583, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_17 :
    ltS31_boxOk 14 ⟨583, 591, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_18 :
    ltS31_boxOk 14 ⟨591, 599, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_19 :
    ltS31_boxOk 14 ⟨599, 607, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_20 :
    ltS31_boxOk 14 ⟨607, 615, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_21 :
    ltS31_boxOk 14 ⟨615, 623, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_22 :
    ltS31_boxOk 14 ⟨623, 631, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_23 :
    ltS31_boxOk 14 ⟨631, 639, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_24 :
    ltS31_boxOk 14 ⟨639, 647, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_25 :
    ltS31_boxOk 14 ⟨647, 655, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_26 :
    ltS31_boxOk 14 ⟨655, 671, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_27 :
    ltS31_boxOk 14 ⟨671, 687, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_28 :
    ltS31_boxOk 14 ⟨687, 703, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_29 :
    ltS31_boxOk 14 ⟨703, 719, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_30 :
    ltS31_boxOk 14 ⟨719, 735, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_31 :
    ltS31_boxOk 14 ⟨735, 751, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_32 :
    ltS31_boxOk 14 ⟨751, 767, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_33 :
    ltS31_boxOk 14 ⟨767, 783, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_34 :
    ltS31_boxOk 14 ⟨783, 799, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_35 :
    ltS31_boxOk 14 ⟨799, 815, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_36 :
    ltS31_boxOk 14 ⟨815, 831, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_37 :
    ltS31_boxOk 14 ⟨831, 847, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_38 :
    ltS31_boxOk 14 ⟨847, 879, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_39 :
    ltS31_boxOk 14 ⟨879, 911, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_40 :
    ltS31_boxOk 14 ⟨911, 943, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_41 :
    ltS31_boxOk 14 ⟨943, 975, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_42 :
    ltS31_boxOk 14 ⟨975, 1007, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_43 :
    ltS31_boxOk 14 ⟨1007, 1039, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_44 :
    ltS31_boxOk 14 ⟨1039, 1071, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_45 :
    ltS31_boxOk 14 ⟨1071, 1103, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_46 :
    ltS31_boxOk 14 ⟨1103, 1135, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_47 :
    ltS31_boxOk 14 ⟨1135, 1167, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_48 :
    ltS31_boxOk 14 ⟨1167, 1199, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_49 :
    ltS31_boxOk 14 ⟨1199, 1263, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_50 :
    ltS31_boxOk 14 ⟨1263, 1327, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_51 :
    ltS31_boxOk 14 ⟨1327, 1391, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_52 :
    ltS31_boxOk 14 ⟨1391, 1455, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_53 :
    ltS31_boxOk 14 ⟨1455, 1519, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_54 :
    ltS31_boxOk 14 ⟨1519, 1583, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_55 :
    ltS31_boxOk 14 ⟨1583, 1647, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_56 :
    ltS31_boxOk 14 ⟨1647, 1711, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_57 :
    ltS31_boxOk 14 ⟨1711, 1775, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_58 :
    ltS31_boxOk 14 ⟨1775, 1839, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_59 :
    ltS31_boxOk 14 ⟨1839, 1903, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_60 :
    ltS31_boxOk 14 ⟨1903, 1967, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_61 :
    ltS31_boxOk 14 ⟨1967, 2095, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_62 :
    ltS31_boxOk 14 ⟨4190, 4399, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp14_63 :
    ltS31_boxOk 14 ⟨4399, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      14 72 1 15 1 ltS31_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp14_63 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp16_0 :
    ltS31_boxOk 16 ⟨544, 545, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_1 :
    ltS31_boxOk 16 ⟨545, 547, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_2 :
    ltS31_boxOk 16 ⟨547, 551, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_3 :
    ltS31_boxOk 16 ⟨551, 555, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_4 :
    ltS31_boxOk 16 ⟨555, 559, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_5 :
    ltS31_boxOk 16 ⟨559, 563, 32, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_6 :
    ltS31_boxOk 16 ⟨563, 571, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_7 :
    ltS31_boxOk 16 ⟨571, 579, 32, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_8 :
    ltS31_boxOk 16 ⟨579, 587, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_9 :
    ltS31_boxOk 16 ⟨587, 595, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_10 :
    ltS31_boxOk 16 ⟨595, 603, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_11 :
    ltS31_boxOk 16 ⟨603, 611, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_12 :
    ltS31_boxOk 16 ⟨611, 619, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_13 :
    ltS31_boxOk 16 ⟨619, 627, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_14 :
    ltS31_boxOk 16 ⟨627, 635, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_15 :
    ltS31_boxOk 16 ⟨635, 643, 32, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_16 :
    ltS31_boxOk 16 ⟨643, 651, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_17 :
    ltS31_boxOk 16 ⟨651, 659, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_18 :
    ltS31_boxOk 16 ⟨659, 667, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_19 :
    ltS31_boxOk 16 ⟨667, 675, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_20 :
    ltS31_boxOk 16 ⟨675, 683, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_21 :
    ltS31_boxOk 16 ⟨683, 691, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_22 :
    ltS31_boxOk 16 ⟨691, 699, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_23 :
    ltS31_boxOk 16 ⟨699, 707, 32, 26, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_24 :
    ltS31_boxOk 16 ⟨707, 723, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_25 :
    ltS31_boxOk 16 ⟨723, 739, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_26 :
    ltS31_boxOk 16 ⟨739, 755, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_27 :
    ltS31_boxOk 16 ⟨755, 771, 32, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_28 :
    ltS31_boxOk 16 ⟨771, 787, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_29 :
    ltS31_boxOk 16 ⟨787, 803, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_30 :
    ltS31_boxOk 16 ⟨803, 819, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_31 :
    ltS31_boxOk 16 ⟨819, 835, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_32 :
    ltS31_boxOk 16 ⟨835, 851, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_33 :
    ltS31_boxOk 16 ⟨851, 867, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_34 :
    ltS31_boxOk 16 ⟨867, 883, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_35 :
    ltS31_boxOk 16 ⟨883, 899, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_36 :
    ltS31_boxOk 16 ⟨899, 915, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_37 :
    ltS31_boxOk 16 ⟨915, 947, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_38 :
    ltS31_boxOk 16 ⟨947, 979, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_39 :
    ltS31_boxOk 16 ⟨979, 1011, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_40 :
    ltS31_boxOk 16 ⟨1011, 1043, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_41 :
    ltS31_boxOk 16 ⟨1043, 1075, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_42 :
    ltS31_boxOk 16 ⟨1075, 1107, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_43 :
    ltS31_boxOk 16 ⟨1107, 1139, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_44 :
    ltS31_boxOk 16 ⟨1139, 1171, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_45 :
    ltS31_boxOk 16 ⟨1171, 1203, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_46 :
    ltS31_boxOk 16 ⟨1203, 1235, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_47 :
    ltS31_boxOk 16 ⟨1235, 1267, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_48 :
    ltS31_boxOk 16 ⟨1267, 1331, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_49 :
    ltS31_boxOk 16 ⟨1331, 1395, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_50 :
    ltS31_boxOk 16 ⟨1395, 1459, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_51 :
    ltS31_boxOk 16 ⟨1459, 1523, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_52 :
    ltS31_boxOk 16 ⟨1523, 1587, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_53 :
    ltS31_boxOk 16 ⟨1587, 1651, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_54 :
    ltS31_boxOk 16 ⟨1651, 1715, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_55 :
    ltS31_boxOk 16 ⟨1715, 1779, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_56 :
    ltS31_boxOk 16 ⟨1779, 1843, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_57 :
    ltS31_boxOk 16 ⟨1843, 1907, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_58 :
    ltS31_boxOk 16 ⟨1907, 1971, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_59 :
    ltS31_boxOk 16 ⟨1971, 2099, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_60 :
    ltS31_boxOk 16 ⟨4198, 4403, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp16_61 :
    ltS31_boxOk 16 ⟨4403, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      16 72 1 17 1 ltS31_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp16_61 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
