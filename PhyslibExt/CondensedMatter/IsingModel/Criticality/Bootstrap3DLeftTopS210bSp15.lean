/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 15 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..32]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp32_0 :
    ltS210b_boxOk 32 ⟨1056, 1057, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_1 :
    ltS210b_boxOk 32 ⟨1057, 1058, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_2 :
    ltS210b_boxOk 32 ⟨1058, 1059, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_3 :
    ltS210b_boxOk 32 ⟨1059, 1060, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_4 :
    ltS210b_boxOk 32 ⟨530, 531, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_5 :
    ltS210b_boxOk 32 ⟨531, 532, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_6 :
    ltS210b_boxOk 32 ⟨532, 533, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_7 :
    ltS210b_boxOk 32 ⟨533, 534, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_8 :
    ltS210b_boxOk 32 ⟨534, 535, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_9 :
    ltS210b_boxOk 32 ⟨535, 536, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_10 :
    ltS210b_boxOk 32 ⟨536, 537, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_11 :
    ltS210b_boxOk 32 ⟨537, 538, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_12 :
    ltS210b_boxOk 32 ⟨538, 539, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_13 :
    ltS210b_boxOk 32 ⟨539, 540, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_14 :
    ltS210b_boxOk 32 ⟨540, 541, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_15 :
    ltS210b_boxOk 32 ⟨541, 542, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_16 :
    ltS210b_boxOk 32 ⟨542, 543, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_17 :
    ltS210b_boxOk 32 ⟨543, 544, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_18 :
    ltS210b_boxOk 32 ⟨544, 545, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_19 :
    ltS210b_boxOk 32 ⟨545, 546, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_20 :
    ltS210b_boxOk 32 ⟨546, 547, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_21 :
    ltS210b_boxOk 32 ⟨547, 548, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_22 :
    ltS210b_boxOk 32 ⟨548, 549, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_23 :
    ltS210b_boxOk 32 ⟨549, 550, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_24 :
    ltS210b_boxOk 32 ⟨550, 551, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_25 :
    ltS210b_boxOk 32 ⟨551, 553, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_26 :
    ltS210b_boxOk 32 ⟨553, 555, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_27 :
    ltS210b_boxOk 32 ⟨555, 557, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_28 :
    ltS210b_boxOk 32 ⟨557, 559, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_29 :
    ltS210b_boxOk 32 ⟨559, 561, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_30 :
    ltS210b_boxOk 32 ⟨561, 563, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_31 :
    ltS210b_boxOk 32 ⟨563, 565, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_32 :
    ltS210b_boxOk 32 ⟨565, 567, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_33 :
    ltS210b_boxOk 32 ⟨567, 569, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_34 :
    ltS210b_boxOk 32 ⟨569, 571, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_35 :
    ltS210b_boxOk 32 ⟨571, 573, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_36 :
    ltS210b_boxOk 32 ⟨573, 575, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_37 :
    ltS210b_boxOk 32 ⟨575, 577, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_38 :
    ltS210b_boxOk 32 ⟨577, 579, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_39 :
    ltS210b_boxOk 32 ⟨579, 581, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_40 :
    ltS210b_boxOk 32 ⟨581, 583, 16, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_41 :
    ltS210b_boxOk 32 ⟨583, 585, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_42 :
    ltS210b_boxOk 32 ⟨585, 587, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_43 :
    ltS210b_boxOk 32 ⟨587, 589, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_44 :
    ltS210b_boxOk 32 ⟨589, 591, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_45 :
    ltS210b_boxOk 32 ⟨591, 593, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_46 :
    ltS210b_boxOk 32 ⟨593, 595, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_47 :
    ltS210b_boxOk 32 ⟨595, 597, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_48 :
    ltS210b_boxOk 32 ⟨597, 599, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_49 :
    ltS210b_boxOk 32 ⟨599, 601, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_50 :
    ltS210b_boxOk 32 ⟨601, 603, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_51 :
    ltS210b_boxOk 32 ⟨603, 605, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_52 :
    ltS210b_boxOk 32 ⟨605, 609, 16, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_53 :
    ltS210b_boxOk 32 ⟨609, 613, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_54 :
    ltS210b_boxOk 32 ⟨613, 617, 16, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_55 :
    ltS210b_boxOk 32 ⟨617, 621, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_56 :
    ltS210b_boxOk 32 ⟨621, 625, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_57 :
    ltS210b_boxOk 32 ⟨625, 629, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_58 :
    ltS210b_boxOk 32 ⟨629, 633, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_59 :
    ltS210b_boxOk 32 ⟨633, 637, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_60 :
    ltS210b_boxOk 32 ⟨637, 641, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_61 :
    ltS210b_boxOk 32 ⟨641, 645, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_62 :
    ltS210b_boxOk 32 ⟨645, 649, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_63 :
    ltS210b_boxOk 32 ⟨649, 653, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_64 :
    ltS210b_boxOk 32 ⟨653, 657, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_65 :
    ltS210b_boxOk 32 ⟨657, 661, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_66 :
    ltS210b_boxOk 32 ⟨661, 665, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_67 :
    ltS210b_boxOk 32 ⟨665, 669, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_68 :
    ltS210b_boxOk 32 ⟨669, 673, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_69 :
    ltS210b_boxOk 32 ⟨673, 677, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_70 :
    ltS210b_boxOk 32 ⟨677, 681, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_71 :
    ltS210b_boxOk 32 ⟨681, 685, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_72 :
    ltS210b_boxOk 32 ⟨685, 689, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_73 :
    ltS210b_boxOk 32 ⟨689, 693, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_74 :
    ltS210b_boxOk 32 ⟨693, 701, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_75 :
    ltS210b_boxOk 32 ⟨701, 709, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_76 :
    ltS210b_boxOk 32 ⟨709, 717, 16, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_77 :
    ltS210b_boxOk 32 ⟨717, 725, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_78 :
    ltS210b_boxOk 32 ⟨725, 733, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_79 :
    ltS210b_boxOk 32 ⟨733, 741, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_80 :
    ltS210b_boxOk 32 ⟨741, 749, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_81 :
    ltS210b_boxOk 32 ⟨749, 757, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_82 :
    ltS210b_boxOk 32 ⟨757, 765, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_83 :
    ltS210b_boxOk 32 ⟨765, 773, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_84 :
    ltS210b_boxOk 32 ⟨773, 781, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_85 :
    ltS210b_boxOk 32 ⟨781, 789, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_86 :
    ltS210b_boxOk 32 ⟨789, 797, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_87 :
    ltS210b_boxOk 32 ⟨797, 805, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_88 :
    ltS210b_boxOk 32 ⟨805, 813, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_89 :
    ltS210b_boxOk 32 ⟨813, 821, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_90 :
    ltS210b_boxOk 32 ⟨821, 829, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_91 :
    ltS210b_boxOk 32 ⟨829, 837, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_92 :
    ltS210b_boxOk 32 ⟨837, 845, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_93 :
    ltS210b_boxOk 32 ⟨845, 861, 16, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_94 :
    ltS210b_boxOk 32 ⟨861, 877, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_95 :
    ltS210b_boxOk 32 ⟨877, 893, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_96 :
    ltS210b_boxOk 32 ⟨893, 909, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_97 :
    ltS210b_boxOk 32 ⟨909, 925, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_98 :
    ltS210b_boxOk 32 ⟨925, 941, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_99 :
    ltS210b_boxOk 32 ⟨941, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp32_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      32 60 1
      637 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      32 60 1
      33 1 (ltS210b_sp32_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_59 <|
  hr
private theorem ltS210b_sp32_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      32 60 1
      637 16 ltS210b_sp32_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp32_99 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      32 60 1
      33 1 ltS210b_sp32_boxes = true :=
  ltS210b_sp32_ok_s0 <|
  ltS210b_sp32_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
