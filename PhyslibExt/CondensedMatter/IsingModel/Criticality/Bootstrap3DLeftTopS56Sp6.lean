/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 6 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..16]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp14_0 :
    ltS56_boxOk 14 ⟨480, 481, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_1 :
    ltS56_boxOk 14 ⟨481, 482, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_2 :
    ltS56_boxOk 14 ⟨482, 483, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_3 :
    ltS56_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_4 :
    ltS56_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_5 :
    ltS56_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_6 :
    ltS56_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_7 :
    ltS56_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_8 :
    ltS56_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_9 :
    ltS56_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_10 :
    ltS56_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_11 :
    ltS56_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_12 :
    ltS56_boxOk 14 ⟨492, 493, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_13 :
    ltS56_boxOk 14 ⟨493, 495, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_14 :
    ltS56_boxOk 14 ⟨495, 497, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_15 :
    ltS56_boxOk 14 ⟨497, 499, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_16 :
    ltS56_boxOk 14 ⟨499, 501, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_17 :
    ltS56_boxOk 14 ⟨501, 503, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_18 :
    ltS56_boxOk 14 ⟨503, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_19 :
    ltS56_boxOk 14 ⟨505, 507, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_20 :
    ltS56_boxOk 14 ⟨507, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_21 :
    ltS56_boxOk 14 ⟨509, 511, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_22 :
    ltS56_boxOk 14 ⟨511, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_23 :
    ltS56_boxOk 14 ⟨513, 515, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_24 :
    ltS56_boxOk 14 ⟨515, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_25 :
    ltS56_boxOk 14 ⟨517, 519, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_26 :
    ltS56_boxOk 14 ⟨519, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_27 :
    ltS56_boxOk 14 ⟨521, 523, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_28 :
    ltS56_boxOk 14 ⟨523, 525, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_29 :
    ltS56_boxOk 14 ⟨525, 529, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_30 :
    ltS56_boxOk 14 ⟨529, 533, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_31 :
    ltS56_boxOk 14 ⟨533, 537, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_32 :
    ltS56_boxOk 14 ⟨537, 541, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_33 :
    ltS56_boxOk 14 ⟨541, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_34 :
    ltS56_boxOk 14 ⟨545, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_35 :
    ltS56_boxOk 14 ⟨549, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_36 :
    ltS56_boxOk 14 ⟨553, 557, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_37 :
    ltS56_boxOk 14 ⟨557, 561, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_38 :
    ltS56_boxOk 14 ⟨561, 565, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_39 :
    ltS56_boxOk 14 ⟨565, 569, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_40 :
    ltS56_boxOk 14 ⟨569, 573, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_41 :
    ltS56_boxOk 14 ⟨573, 577, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_42 :
    ltS56_boxOk 14 ⟨577, 581, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_43 :
    ltS56_boxOk 14 ⟨581, 589, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_44 :
    ltS56_boxOk 14 ⟨589, 597, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_45 :
    ltS56_boxOk 14 ⟨597, 605, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_46 :
    ltS56_boxOk 14 ⟨605, 613, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_47 :
    ltS56_boxOk 14 ⟨613, 621, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_48 :
    ltS56_boxOk 14 ⟨621, 629, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_49 :
    ltS56_boxOk 14 ⟨629, 637, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_50 :
    ltS56_boxOk 14 ⟨637, 645, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_51 :
    ltS56_boxOk 14 ⟨645, 653, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_52 :
    ltS56_boxOk 14 ⟨653, 661, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_53 :
    ltS56_boxOk 14 ⟨661, 669, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_54 :
    ltS56_boxOk 14 ⟨669, 677, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_55 :
    ltS56_boxOk 14 ⟨677, 685, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_56 :
    ltS56_boxOk 14 ⟨685, 701, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_57 :
    ltS56_boxOk 14 ⟨701, 717, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_58 :
    ltS56_boxOk 14 ⟨717, 733, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_59 :
    ltS56_boxOk 14 ⟨733, 749, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_60 :
    ltS56_boxOk 14 ⟨749, 765, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_61 :
    ltS56_boxOk 14 ⟨765, 781, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_62 :
    ltS56_boxOk 14 ⟨781, 797, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_63 :
    ltS56_boxOk 14 ⟨797, 813, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_64 :
    ltS56_boxOk 14 ⟨813, 829, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_65 :
    ltS56_boxOk 14 ⟨829, 845, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_66 :
    ltS56_boxOk 14 ⟨845, 861, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_67 :
    ltS56_boxOk 14 ⟨861, 893, 32, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_68 :
    ltS56_boxOk 14 ⟨893, 925, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_69 :
    ltS56_boxOk 14 ⟨925, 957, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_70 :
    ltS56_boxOk 14 ⟨957, 989, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_71 :
    ltS56_boxOk 14 ⟨989, 1021, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_72 :
    ltS56_boxOk 14 ⟨1021, 1053, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_73 :
    ltS56_boxOk 14 ⟨1053, 1085, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_74 :
    ltS56_boxOk 14 ⟨1085, 1117, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_75 :
    ltS56_boxOk 14 ⟨1117, 1149, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_76 :
    ltS56_boxOk 14 ⟨1149, 1181, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_77 :
    ltS56_boxOk 14 ⟨1181, 1245, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_78 :
    ltS56_boxOk 14 ⟨1245, 1309, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_79 :
    ltS56_boxOk 14 ⟨1309, 1373, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_80 :
    ltS56_boxOk 14 ⟨1373, 1437, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_81 :
    ltS56_boxOk 14 ⟨1437, 1501, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_82 :
    ltS56_boxOk 14 ⟨1501, 1565, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_83 :
    ltS56_boxOk 14 ⟨1565, 1629, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_84 :
    ltS56_boxOk 14 ⟨1629, 1693, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_85 :
    ltS56_boxOk 14 ⟨1693, 1757, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_86 :
    ltS56_boxOk 14 ⟨1757, 1821, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_87 :
    ltS56_boxOk 14 ⟨1821, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp14_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      14 60 1
      749 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      14 60 1
      15 1 (ltS56_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_59 <|
  hr
private theorem ltS56_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      14 60 1
      749 32 ltS56_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp14_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS56_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      14 60 1
      15 1 ltS56_sp14_boxes = true :=
  ltS56_sp14_ok_s0 <|
  ltS56_sp14_ok_last

private theorem ltS56_sp16_0 :
    ltS56_boxOk 16 ⟨544, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_1 :
    ltS56_boxOk 16 ⟨545, 547, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_2 :
    ltS56_boxOk 16 ⟨547, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_3 :
    ltS56_boxOk 16 ⟨549, 551, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_4 :
    ltS56_boxOk 16 ⟨551, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_5 :
    ltS56_boxOk 16 ⟨553, 555, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_6 :
    ltS56_boxOk 16 ⟨555, 557, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_7 :
    ltS56_boxOk 16 ⟨557, 559, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_8 :
    ltS56_boxOk 16 ⟨559, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_9 :
    ltS56_boxOk 16 ⟨561, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_10 :
    ltS56_boxOk 16 ⟨563, 565, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_11 :
    ltS56_boxOk 16 ⟨565, 567, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_12 :
    ltS56_boxOk 16 ⟨567, 569, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_13 :
    ltS56_boxOk 16 ⟨569, 571, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_14 :
    ltS56_boxOk 16 ⟨571, 573, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_15 :
    ltS56_boxOk 16 ⟨573, 577, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_16 :
    ltS56_boxOk 16 ⟨577, 581, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_17 :
    ltS56_boxOk 16 ⟨581, 585, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_18 :
    ltS56_boxOk 16 ⟨585, 589, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_19 :
    ltS56_boxOk 16 ⟨589, 593, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_20 :
    ltS56_boxOk 16 ⟨593, 597, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_21 :
    ltS56_boxOk 16 ⟨597, 601, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_22 :
    ltS56_boxOk 16 ⟨601, 605, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_23 :
    ltS56_boxOk 16 ⟨605, 609, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_24 :
    ltS56_boxOk 16 ⟨609, 613, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_25 :
    ltS56_boxOk 16 ⟨613, 617, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_26 :
    ltS56_boxOk 16 ⟨617, 621, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_27 :
    ltS56_boxOk 16 ⟨621, 625, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_28 :
    ltS56_boxOk 16 ⟨625, 629, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_29 :
    ltS56_boxOk 16 ⟨629, 637, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_30 :
    ltS56_boxOk 16 ⟨637, 645, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_31 :
    ltS56_boxOk 16 ⟨645, 653, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_32 :
    ltS56_boxOk 16 ⟨653, 661, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_33 :
    ltS56_boxOk 16 ⟨661, 669, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_34 :
    ltS56_boxOk 16 ⟨669, 677, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_35 :
    ltS56_boxOk 16 ⟨677, 685, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_36 :
    ltS56_boxOk 16 ⟨685, 693, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_37 :
    ltS56_boxOk 16 ⟨693, 701, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_38 :
    ltS56_boxOk 16 ⟨701, 709, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_39 :
    ltS56_boxOk 16 ⟨709, 717, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_40 :
    ltS56_boxOk 16 ⟨717, 725, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_41 :
    ltS56_boxOk 16 ⟨725, 741, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_42 :
    ltS56_boxOk 16 ⟨741, 757, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_43 :
    ltS56_boxOk 16 ⟨757, 773, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_44 :
    ltS56_boxOk 16 ⟨773, 789, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_45 :
    ltS56_boxOk 16 ⟨789, 805, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_46 :
    ltS56_boxOk 16 ⟨805, 821, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_47 :
    ltS56_boxOk 16 ⟨821, 837, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_48 :
    ltS56_boxOk 16 ⟨837, 853, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_49 :
    ltS56_boxOk 16 ⟨853, 869, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_50 :
    ltS56_boxOk 16 ⟨869, 885, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_51 :
    ltS56_boxOk 16 ⟨885, 901, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_52 :
    ltS56_boxOk 16 ⟨901, 933, 32, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_53 :
    ltS56_boxOk 16 ⟨933, 965, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_54 :
    ltS56_boxOk 16 ⟨965, 997, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_55 :
    ltS56_boxOk 16 ⟨997, 1029, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_56 :
    ltS56_boxOk 16 ⟨1029, 1061, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_57 :
    ltS56_boxOk 16 ⟨1061, 1093, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_58 :
    ltS56_boxOk 16 ⟨1093, 1125, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_59 :
    ltS56_boxOk 16 ⟨1125, 1157, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_60 :
    ltS56_boxOk 16 ⟨1157, 1189, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_61 :
    ltS56_boxOk 16 ⟨1189, 1221, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_62 :
    ltS56_boxOk 16 ⟨1221, 1285, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_63 :
    ltS56_boxOk 16 ⟨1285, 1349, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_64 :
    ltS56_boxOk 16 ⟨1349, 1413, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_65 :
    ltS56_boxOk 16 ⟨1413, 1477, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_66 :
    ltS56_boxOk 16 ⟨1477, 1541, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_67 :
    ltS56_boxOk 16 ⟨1541, 1605, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_68 :
    ltS56_boxOk 16 ⟨1605, 1669, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_69 :
    ltS56_boxOk 16 ⟨1669, 1733, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_70 :
    ltS56_boxOk 16 ⟨1733, 1797, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_71 :
    ltS56_boxOk 16 ⟨3594, 3717, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp16_72 :
    ltS56_boxOk 16 ⟨3717, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS56_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      16 60 1 17 1 ltS56_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp16_72 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
