/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS54Core

/-!
# Single Spin Chunk 6 for `[0.5140, 0.5145] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS54` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS54_sp14_0 :
    ltS54_boxOk 14 ⟨480, 481, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_1 :
    ltS54_boxOk 14 ⟨481, 482, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_2 :
    ltS54_boxOk 14 ⟨482, 483, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_3 :
    ltS54_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_4 :
    ltS54_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_5 :
    ltS54_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_6 :
    ltS54_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_7 :
    ltS54_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_8 :
    ltS54_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_9 :
    ltS54_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_10 :
    ltS54_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_11 :
    ltS54_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_12 :
    ltS54_boxOk 14 ⟨492, 493, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_13 :
    ltS54_boxOk 14 ⟨493, 495, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_14 :
    ltS54_boxOk 14 ⟨495, 497, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_15 :
    ltS54_boxOk 14 ⟨497, 499, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_16 :
    ltS54_boxOk 14 ⟨499, 501, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_17 :
    ltS54_boxOk 14 ⟨501, 503, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_18 :
    ltS54_boxOk 14 ⟨503, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_19 :
    ltS54_boxOk 14 ⟨505, 507, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_20 :
    ltS54_boxOk 14 ⟨507, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_21 :
    ltS54_boxOk 14 ⟨509, 511, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_22 :
    ltS54_boxOk 14 ⟨511, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_23 :
    ltS54_boxOk 14 ⟨513, 515, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_24 :
    ltS54_boxOk 14 ⟨515, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_25 :
    ltS54_boxOk 14 ⟨517, 519, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_26 :
    ltS54_boxOk 14 ⟨519, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_27 :
    ltS54_boxOk 14 ⟨521, 523, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_28 :
    ltS54_boxOk 14 ⟨523, 525, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_29 :
    ltS54_boxOk 14 ⟨525, 529, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_30 :
    ltS54_boxOk 14 ⟨529, 533, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_31 :
    ltS54_boxOk 14 ⟨533, 537, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_32 :
    ltS54_boxOk 14 ⟨537, 541, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_33 :
    ltS54_boxOk 14 ⟨541, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_34 :
    ltS54_boxOk 14 ⟨545, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_35 :
    ltS54_boxOk 14 ⟨549, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_36 :
    ltS54_boxOk 14 ⟨553, 557, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_37 :
    ltS54_boxOk 14 ⟨557, 561, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_38 :
    ltS54_boxOk 14 ⟨561, 565, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_39 :
    ltS54_boxOk 14 ⟨565, 569, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_40 :
    ltS54_boxOk 14 ⟨569, 573, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_41 :
    ltS54_boxOk 14 ⟨573, 577, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_42 :
    ltS54_boxOk 14 ⟨577, 581, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_43 :
    ltS54_boxOk 14 ⟨581, 589, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_44 :
    ltS54_boxOk 14 ⟨589, 597, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_45 :
    ltS54_boxOk 14 ⟨597, 605, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_46 :
    ltS54_boxOk 14 ⟨605, 613, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_47 :
    ltS54_boxOk 14 ⟨613, 621, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_48 :
    ltS54_boxOk 14 ⟨621, 629, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_49 :
    ltS54_boxOk 14 ⟨629, 637, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_50 :
    ltS54_boxOk 14 ⟨637, 645, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_51 :
    ltS54_boxOk 14 ⟨645, 653, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_52 :
    ltS54_boxOk 14 ⟨653, 661, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_53 :
    ltS54_boxOk 14 ⟨661, 669, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_54 :
    ltS54_boxOk 14 ⟨669, 677, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_55 :
    ltS54_boxOk 14 ⟨677, 693, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_56 :
    ltS54_boxOk 14 ⟨693, 709, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_57 :
    ltS54_boxOk 14 ⟨709, 725, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_58 :
    ltS54_boxOk 14 ⟨725, 741, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_59 :
    ltS54_boxOk 14 ⟨741, 757, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_60 :
    ltS54_boxOk 14 ⟨757, 773, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_61 :
    ltS54_boxOk 14 ⟨773, 789, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_62 :
    ltS54_boxOk 14 ⟨789, 805, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_63 :
    ltS54_boxOk 14 ⟨805, 821, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_64 :
    ltS54_boxOk 14 ⟨821, 837, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_65 :
    ltS54_boxOk 14 ⟨837, 853, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_66 :
    ltS54_boxOk 14 ⟨853, 885, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_67 :
    ltS54_boxOk 14 ⟨885, 917, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_68 :
    ltS54_boxOk 14 ⟨917, 949, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_69 :
    ltS54_boxOk 14 ⟨949, 981, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_70 :
    ltS54_boxOk 14 ⟨981, 1013, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_71 :
    ltS54_boxOk 14 ⟨1013, 1045, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_72 :
    ltS54_boxOk 14 ⟨1045, 1077, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_73 :
    ltS54_boxOk 14 ⟨1077, 1109, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_74 :
    ltS54_boxOk 14 ⟨1109, 1141, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_75 :
    ltS54_boxOk 14 ⟨1141, 1173, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_76 :
    ltS54_boxOk 14 ⟨1173, 1205, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_77 :
    ltS54_boxOk 14 ⟨1205, 1269, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_78 :
    ltS54_boxOk 14 ⟨1269, 1333, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_79 :
    ltS54_boxOk 14 ⟨1333, 1397, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_80 :
    ltS54_boxOk 14 ⟨1397, 1461, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_81 :
    ltS54_boxOk 14 ⟨1461, 1525, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_82 :
    ltS54_boxOk 14 ⟨1525, 1589, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_83 :
    ltS54_boxOk 14 ⟨1589, 1653, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_84 :
    ltS54_boxOk 14 ⟨1653, 1717, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_85 :
    ltS54_boxOk 14 ⟨1717, 1781, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_86 :
    ltS54_boxOk 14 ⟨1781, 1845, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_87 :
    ltS54_boxOk 14 ⟨1845, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp14_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      14 60 1
      757 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      14 60 1
      15 1 (ltS54_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_59 <|
  hr
private theorem ltS54_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      14 60 1
      757 32 ltS54_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp14_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS54_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      14 60 1
      15 1 ltS54_sp14_boxes = true :=
  ltS54_sp14_ok_s0 <|
  ltS54_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
