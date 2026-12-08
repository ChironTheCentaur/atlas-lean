/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 13 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [28..28]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp28_0 :
    ltS20_boxOk 28 ⟨928, 929, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_1 :
    ltS20_boxOk 28 ⟨929, 930, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_2 :
    ltS20_boxOk 28 ⟨930, 931, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_3 :
    ltS20_boxOk 28 ⟨931, 932, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_4 :
    ltS20_boxOk 28 ⟨932, 933, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_5 :
    ltS20_boxOk 28 ⟨933, 934, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_6 :
    ltS20_boxOk 28 ⟨467, 468, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_7 :
    ltS20_boxOk 28 ⟨468, 469, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_8 :
    ltS20_boxOk 28 ⟨469, 470, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_9 :
    ltS20_boxOk 28 ⟨470, 471, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_10 :
    ltS20_boxOk 28 ⟨471, 472, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_11 :
    ltS20_boxOk 28 ⟨472, 473, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_12 :
    ltS20_boxOk 28 ⟨473, 474, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_13 :
    ltS20_boxOk 28 ⟨474, 475, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_14 :
    ltS20_boxOk 28 ⟨475, 476, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_15 :
    ltS20_boxOk 28 ⟨476, 477, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_16 :
    ltS20_boxOk 28 ⟨477, 478, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_17 :
    ltS20_boxOk 28 ⟨478, 479, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_18 :
    ltS20_boxOk 28 ⟨479, 480, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_19 :
    ltS20_boxOk 28 ⟨480, 481, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_20 :
    ltS20_boxOk 28 ⟨481, 482, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_21 :
    ltS20_boxOk 28 ⟨482, 483, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_22 :
    ltS20_boxOk 28 ⟨483, 484, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_23 :
    ltS20_boxOk 28 ⟨484, 485, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_24 :
    ltS20_boxOk 28 ⟨485, 486, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_25 :
    ltS20_boxOk 28 ⟨486, 487, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_26 :
    ltS20_boxOk 28 ⟨487, 488, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_27 :
    ltS20_boxOk 28 ⟨488, 489, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_28 :
    ltS20_boxOk 28 ⟨489, 490, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_29 :
    ltS20_boxOk 28 ⟨490, 491, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_30 :
    ltS20_boxOk 28 ⟨491, 493, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_31 :
    ltS20_boxOk 28 ⟨493, 495, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_32 :
    ltS20_boxOk 28 ⟨495, 497, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_33 :
    ltS20_boxOk 28 ⟨497, 499, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_34 :
    ltS20_boxOk 28 ⟨499, 501, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_35 :
    ltS20_boxOk 28 ⟨501, 503, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_36 :
    ltS20_boxOk 28 ⟨503, 505, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_37 :
    ltS20_boxOk 28 ⟨505, 507, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_38 :
    ltS20_boxOk 28 ⟨507, 509, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_39 :
    ltS20_boxOk 28 ⟨509, 511, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_40 :
    ltS20_boxOk 28 ⟨511, 513, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_41 :
    ltS20_boxOk 28 ⟨513, 515, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_42 :
    ltS20_boxOk 28 ⟨515, 517, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_43 :
    ltS20_boxOk 28 ⟨517, 519, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_44 :
    ltS20_boxOk 28 ⟨519, 521, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_45 :
    ltS20_boxOk 28 ⟨521, 523, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_46 :
    ltS20_boxOk 28 ⟨523, 525, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_47 :
    ltS20_boxOk 28 ⟨525, 527, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_48 :
    ltS20_boxOk 28 ⟨527, 529, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_49 :
    ltS20_boxOk 28 ⟨529, 531, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_50 :
    ltS20_boxOk 28 ⟨531, 533, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_51 :
    ltS20_boxOk 28 ⟨533, 535, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_52 :
    ltS20_boxOk 28 ⟨535, 537, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_53 :
    ltS20_boxOk 28 ⟨537, 539, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_54 :
    ltS20_boxOk 28 ⟨539, 541, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_55 :
    ltS20_boxOk 28 ⟨541, 543, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_56 :
    ltS20_boxOk 28 ⟨543, 545, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_57 :
    ltS20_boxOk 28 ⟨545, 549, 16, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_58 :
    ltS20_boxOk 28 ⟨549, 553, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_59 :
    ltS20_boxOk 28 ⟨553, 557, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_60 :
    ltS20_boxOk 28 ⟨557, 561, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_61 :
    ltS20_boxOk 28 ⟨561, 565, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_62 :
    ltS20_boxOk 28 ⟨565, 569, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_63 :
    ltS20_boxOk 28 ⟨569, 573, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_64 :
    ltS20_boxOk 28 ⟨573, 577, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_65 :
    ltS20_boxOk 28 ⟨577, 581, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_66 :
    ltS20_boxOk 28 ⟨581, 585, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_67 :
    ltS20_boxOk 28 ⟨585, 589, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_68 :
    ltS20_boxOk 28 ⟨589, 593, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_69 :
    ltS20_boxOk 28 ⟨593, 597, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_70 :
    ltS20_boxOk 28 ⟨597, 601, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_71 :
    ltS20_boxOk 28 ⟨601, 605, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_72 :
    ltS20_boxOk 28 ⟨605, 609, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_73 :
    ltS20_boxOk 28 ⟨609, 613, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_74 :
    ltS20_boxOk 28 ⟨613, 617, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_75 :
    ltS20_boxOk 28 ⟨617, 621, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_76 :
    ltS20_boxOk 28 ⟨621, 625, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_77 :
    ltS20_boxOk 28 ⟨625, 629, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_78 :
    ltS20_boxOk 28 ⟨629, 633, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_79 :
    ltS20_boxOk 28 ⟨633, 641, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_80 :
    ltS20_boxOk 28 ⟨641, 649, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_81 :
    ltS20_boxOk 28 ⟨649, 657, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_82 :
    ltS20_boxOk 28 ⟨657, 665, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_83 :
    ltS20_boxOk 28 ⟨665, 673, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_84 :
    ltS20_boxOk 28 ⟨673, 681, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_85 :
    ltS20_boxOk 28 ⟨681, 689, 16, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_86 :
    ltS20_boxOk 28 ⟨689, 697, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_87 :
    ltS20_boxOk 28 ⟨697, 705, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_88 :
    ltS20_boxOk 28 ⟨705, 713, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_89 :
    ltS20_boxOk 28 ⟨713, 721, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_90 :
    ltS20_boxOk 28 ⟨721, 729, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_91 :
    ltS20_boxOk 28 ⟨729, 737, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_92 :
    ltS20_boxOk 28 ⟨737, 745, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_93 :
    ltS20_boxOk 28 ⟨745, 753, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_94 :
    ltS20_boxOk 28 ⟨753, 761, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_95 :
    ltS20_boxOk 28 ⟨761, 769, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_96 :
    ltS20_boxOk 28 ⟨769, 777, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_97 :
    ltS20_boxOk 28 ⟨777, 785, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_98 :
    ltS20_boxOk 28 ⟨785, 793, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_99 :
    ltS20_boxOk 28 ⟨793, 809, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_100 :
    ltS20_boxOk 28 ⟨809, 825, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_101 :
    ltS20_boxOk 28 ⟨825, 841, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_102 :
    ltS20_boxOk 28 ⟨841, 857, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_103 :
    ltS20_boxOk 28 ⟨857, 873, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_104 :
    ltS20_boxOk 28 ⟨1746, 1769, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_105 :
    ltS20_boxOk 28 ⟨1769, 1792, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp28_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      28 56 1
      557 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      28 56 1
      29 1 (ltS20_sp28_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_59 <|
  hr
private theorem ltS20_sp28_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      28 56 1
      557 16 ltS20_sp28_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp28_105 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp28_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      28 56 1
      29 1 ltS20_sp28_boxes = true :=
  ltS20_sp28_ok_s0 <|
  ltS20_sp28_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
