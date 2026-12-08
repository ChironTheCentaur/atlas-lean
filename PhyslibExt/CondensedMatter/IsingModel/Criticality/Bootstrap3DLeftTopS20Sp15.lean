/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 15 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [32..32]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp32_0 :
    ltS20_boxOk 32 ⟨1056, 1057, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_1 :
    ltS20_boxOk 32 ⟨1057, 1058, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_2 :
    ltS20_boxOk 32 ⟨1058, 1059, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_3 :
    ltS20_boxOk 32 ⟨1059, 1060, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_4 :
    ltS20_boxOk 32 ⟨530, 531, 16, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_5 :
    ltS20_boxOk 32 ⟨531, 532, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_6 :
    ltS20_boxOk 32 ⟨532, 533, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_7 :
    ltS20_boxOk 32 ⟨533, 534, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_8 :
    ltS20_boxOk 32 ⟨534, 535, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_9 :
    ltS20_boxOk 32 ⟨535, 536, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_10 :
    ltS20_boxOk 32 ⟨536, 537, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_11 :
    ltS20_boxOk 32 ⟨537, 538, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_12 :
    ltS20_boxOk 32 ⟨538, 539, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_13 :
    ltS20_boxOk 32 ⟨539, 540, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_14 :
    ltS20_boxOk 32 ⟨540, 541, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_15 :
    ltS20_boxOk 32 ⟨541, 542, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_16 :
    ltS20_boxOk 32 ⟨542, 543, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_17 :
    ltS20_boxOk 32 ⟨543, 544, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_18 :
    ltS20_boxOk 32 ⟨544, 545, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_19 :
    ltS20_boxOk 32 ⟨545, 546, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_20 :
    ltS20_boxOk 32 ⟨546, 547, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_21 :
    ltS20_boxOk 32 ⟨547, 548, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_22 :
    ltS20_boxOk 32 ⟨548, 549, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_23 :
    ltS20_boxOk 32 ⟨549, 550, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_24 :
    ltS20_boxOk 32 ⟨550, 551, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_25 :
    ltS20_boxOk 32 ⟨551, 553, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_26 :
    ltS20_boxOk 32 ⟨553, 555, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_27 :
    ltS20_boxOk 32 ⟨555, 557, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_28 :
    ltS20_boxOk 32 ⟨557, 559, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_29 :
    ltS20_boxOk 32 ⟨559, 561, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_30 :
    ltS20_boxOk 32 ⟨561, 563, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_31 :
    ltS20_boxOk 32 ⟨563, 565, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_32 :
    ltS20_boxOk 32 ⟨565, 567, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_33 :
    ltS20_boxOk 32 ⟨567, 569, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_34 :
    ltS20_boxOk 32 ⟨569, 571, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_35 :
    ltS20_boxOk 32 ⟨571, 573, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_36 :
    ltS20_boxOk 32 ⟨573, 575, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_37 :
    ltS20_boxOk 32 ⟨575, 577, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_38 :
    ltS20_boxOk 32 ⟨577, 579, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_39 :
    ltS20_boxOk 32 ⟨579, 581, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_40 :
    ltS20_boxOk 32 ⟨581, 583, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_41 :
    ltS20_boxOk 32 ⟨583, 585, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_42 :
    ltS20_boxOk 32 ⟨585, 587, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_43 :
    ltS20_boxOk 32 ⟨587, 589, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_44 :
    ltS20_boxOk 32 ⟨589, 591, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_45 :
    ltS20_boxOk 32 ⟨591, 593, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_46 :
    ltS20_boxOk 32 ⟨593, 595, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_47 :
    ltS20_boxOk 32 ⟨595, 597, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_48 :
    ltS20_boxOk 32 ⟨597, 599, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_49 :
    ltS20_boxOk 32 ⟨599, 601, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_50 :
    ltS20_boxOk 32 ⟨601, 603, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_51 :
    ltS20_boxOk 32 ⟨603, 605, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_52 :
    ltS20_boxOk 32 ⟨605, 609, 16, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_53 :
    ltS20_boxOk 32 ⟨609, 613, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_54 :
    ltS20_boxOk 32 ⟨613, 617, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_55 :
    ltS20_boxOk 32 ⟨617, 621, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_56 :
    ltS20_boxOk 32 ⟨621, 625, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_57 :
    ltS20_boxOk 32 ⟨625, 629, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_58 :
    ltS20_boxOk 32 ⟨629, 633, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_59 :
    ltS20_boxOk 32 ⟨633, 637, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_60 :
    ltS20_boxOk 32 ⟨637, 641, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_61 :
    ltS20_boxOk 32 ⟨641, 645, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_62 :
    ltS20_boxOk 32 ⟨645, 649, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_63 :
    ltS20_boxOk 32 ⟨649, 653, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_64 :
    ltS20_boxOk 32 ⟨653, 657, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_65 :
    ltS20_boxOk 32 ⟨657, 661, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_66 :
    ltS20_boxOk 32 ⟨661, 665, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_67 :
    ltS20_boxOk 32 ⟨665, 669, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_68 :
    ltS20_boxOk 32 ⟨669, 673, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_69 :
    ltS20_boxOk 32 ⟨673, 677, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_70 :
    ltS20_boxOk 32 ⟨677, 681, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_71 :
    ltS20_boxOk 32 ⟨681, 685, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_72 :
    ltS20_boxOk 32 ⟨685, 689, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_73 :
    ltS20_boxOk 32 ⟨689, 697, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_74 :
    ltS20_boxOk 32 ⟨697, 705, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_75 :
    ltS20_boxOk 32 ⟨705, 713, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_76 :
    ltS20_boxOk 32 ⟨713, 721, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_77 :
    ltS20_boxOk 32 ⟨721, 729, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_78 :
    ltS20_boxOk 32 ⟨729, 737, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_79 :
    ltS20_boxOk 32 ⟨737, 745, 16, 5, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_80 :
    ltS20_boxOk 32 ⟨745, 753, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_81 :
    ltS20_boxOk 32 ⟨753, 761, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_82 :
    ltS20_boxOk 32 ⟨761, 769, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_83 :
    ltS20_boxOk 32 ⟨769, 777, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_84 :
    ltS20_boxOk 32 ⟨777, 785, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_85 :
    ltS20_boxOk 32 ⟨785, 793, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_86 :
    ltS20_boxOk 32 ⟨793, 801, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_87 :
    ltS20_boxOk 32 ⟨801, 809, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_88 :
    ltS20_boxOk 32 ⟨809, 817, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_89 :
    ltS20_boxOk 32 ⟨817, 825, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_90 :
    ltS20_boxOk 32 ⟨825, 833, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_91 :
    ltS20_boxOk 32 ⟨833, 841, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_92 :
    ltS20_boxOk 32 ⟨841, 849, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_93 :
    ltS20_boxOk 32 ⟨849, 865, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_94 :
    ltS20_boxOk 32 ⟨1730, 1761, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_95 :
    ltS20_boxOk 32 ⟨1761, 1792, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp32_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      32 56 1
      637 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      32 56 1
      33 1 (ltS20_sp32_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_59 <|
  hr
private theorem ltS20_sp32_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      32 56 1
      637 16 ltS20_sp32_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp32_95 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp32_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      32 56 1
      33 1 ltS20_sp32_boxes = true :=
  ltS20_sp32_ok_s0 <|
  ltS20_sp32_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
