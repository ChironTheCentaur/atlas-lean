/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 6 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp14_0 :
    ltS65_boxOk 14 ⟨960, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_1 :
    ltS65_boxOk 14 ⟨961, 962, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_2 :
    ltS65_boxOk 14 ⟨481, 482, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_3 :
    ltS65_boxOk 14 ⟨482, 483, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_4 :
    ltS65_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_5 :
    ltS65_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_6 :
    ltS65_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_7 :
    ltS65_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_8 :
    ltS65_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_9 :
    ltS65_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_10 :
    ltS65_boxOk 14 ⟨489, 490, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_11 :
    ltS65_boxOk 14 ⟨490, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_12 :
    ltS65_boxOk 14 ⟨491, 492, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_13 :
    ltS65_boxOk 14 ⟨492, 493, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_14 :
    ltS65_boxOk 14 ⟨493, 494, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_15 :
    ltS65_boxOk 14 ⟨494, 495, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_16 :
    ltS65_boxOk 14 ⟨495, 496, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_17 :
    ltS65_boxOk 14 ⟨496, 497, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_18 :
    ltS65_boxOk 14 ⟨497, 499, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_19 :
    ltS65_boxOk 14 ⟨499, 501, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_20 :
    ltS65_boxOk 14 ⟨501, 503, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_21 :
    ltS65_boxOk 14 ⟨503, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_22 :
    ltS65_boxOk 14 ⟨505, 507, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_23 :
    ltS65_boxOk 14 ⟨507, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_24 :
    ltS65_boxOk 14 ⟨509, 511, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_25 :
    ltS65_boxOk 14 ⟨511, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_26 :
    ltS65_boxOk 14 ⟨513, 515, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_27 :
    ltS65_boxOk 14 ⟨515, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_28 :
    ltS65_boxOk 14 ⟨517, 519, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_29 :
    ltS65_boxOk 14 ⟨519, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_30 :
    ltS65_boxOk 14 ⟨521, 523, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_31 :
    ltS65_boxOk 14 ⟨523, 525, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_32 :
    ltS65_boxOk 14 ⟨525, 527, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_33 :
    ltS65_boxOk 14 ⟨527, 529, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_34 :
    ltS65_boxOk 14 ⟨529, 531, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_35 :
    ltS65_boxOk 14 ⟨531, 533, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_36 :
    ltS65_boxOk 14 ⟨533, 535, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_37 :
    ltS65_boxOk 14 ⟨535, 537, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_38 :
    ltS65_boxOk 14 ⟨537, 541, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_39 :
    ltS65_boxOk 14 ⟨541, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_40 :
    ltS65_boxOk 14 ⟨545, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_41 :
    ltS65_boxOk 14 ⟨549, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_42 :
    ltS65_boxOk 14 ⟨553, 557, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_43 :
    ltS65_boxOk 14 ⟨557, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_44 :
    ltS65_boxOk 14 ⟨561, 565, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_45 :
    ltS65_boxOk 14 ⟨565, 569, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_46 :
    ltS65_boxOk 14 ⟨569, 573, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_47 :
    ltS65_boxOk 14 ⟨573, 577, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_48 :
    ltS65_boxOk 14 ⟨577, 581, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_49 :
    ltS65_boxOk 14 ⟨581, 585, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_50 :
    ltS65_boxOk 14 ⟨585, 589, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_51 :
    ltS65_boxOk 14 ⟨589, 593, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_52 :
    ltS65_boxOk 14 ⟨593, 597, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_53 :
    ltS65_boxOk 14 ⟨597, 601, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_54 :
    ltS65_boxOk 14 ⟨601, 609, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_55 :
    ltS65_boxOk 14 ⟨609, 617, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_56 :
    ltS65_boxOk 14 ⟨617, 625, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_57 :
    ltS65_boxOk 14 ⟨625, 633, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_58 :
    ltS65_boxOk 14 ⟨633, 641, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_59 :
    ltS65_boxOk 14 ⟨641, 649, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_60 :
    ltS65_boxOk 14 ⟨649, 657, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_61 :
    ltS65_boxOk 14 ⟨657, 665, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_62 :
    ltS65_boxOk 14 ⟨665, 673, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_63 :
    ltS65_boxOk 14 ⟨673, 681, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_64 :
    ltS65_boxOk 14 ⟨681, 689, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_65 :
    ltS65_boxOk 14 ⟨689, 697, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_66 :
    ltS65_boxOk 14 ⟨697, 705, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_67 :
    ltS65_boxOk 14 ⟨705, 713, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_68 :
    ltS65_boxOk 14 ⟨713, 729, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_69 :
    ltS65_boxOk 14 ⟨729, 745, 32, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_70 :
    ltS65_boxOk 14 ⟨745, 761, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_71 :
    ltS65_boxOk 14 ⟨761, 777, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_72 :
    ltS65_boxOk 14 ⟨777, 793, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_73 :
    ltS65_boxOk 14 ⟨793, 809, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_74 :
    ltS65_boxOk 14 ⟨809, 825, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_75 :
    ltS65_boxOk 14 ⟨825, 841, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_76 :
    ltS65_boxOk 14 ⟨841, 857, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_77 :
    ltS65_boxOk 14 ⟨857, 873, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_78 :
    ltS65_boxOk 14 ⟨873, 889, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_79 :
    ltS65_boxOk 14 ⟨889, 905, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_80 :
    ltS65_boxOk 14 ⟨905, 921, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_81 :
    ltS65_boxOk 14 ⟨921, 953, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_82 :
    ltS65_boxOk 14 ⟨953, 985, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_83 :
    ltS65_boxOk 14 ⟨985, 1017, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_84 :
    ltS65_boxOk 14 ⟨1017, 1049, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_85 :
    ltS65_boxOk 14 ⟨1049, 1081, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_86 :
    ltS65_boxOk 14 ⟨1081, 1113, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_87 :
    ltS65_boxOk 14 ⟨1113, 1145, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_88 :
    ltS65_boxOk 14 ⟨1145, 1177, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_89 :
    ltS65_boxOk 14 ⟨1177, 1209, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_90 :
    ltS65_boxOk 14 ⟨1209, 1241, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_91 :
    ltS65_boxOk 14 ⟨1241, 1273, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_92 :
    ltS65_boxOk 14 ⟨1273, 1305, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_93 :
    ltS65_boxOk 14 ⟨1305, 1337, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_94 :
    ltS65_boxOk 14 ⟨1337, 1401, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_95 :
    ltS65_boxOk 14 ⟨1401, 1465, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_96 :
    ltS65_boxOk 14 ⟨1465, 1529, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_97 :
    ltS65_boxOk 14 ⟨1529, 1593, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_98 :
    ltS65_boxOk 14 ⟨1593, 1657, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_99 :
    ltS65_boxOk 14 ⟨1657, 1721, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_100 :
    ltS65_boxOk 14 ⟨1721, 1785, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_101 :
    ltS65_boxOk 14 ⟨1785, 1849, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_102 :
    ltS65_boxOk 14 ⟨1849, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp14_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      14 60 1
      649 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      14 60 1
      15 1 (ltS65_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_59 <|
  hr
private theorem ltS65_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      14 60 1
      649 32 ltS65_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp14_102 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      14 60 1
      15 1 ltS65_sp14_boxes = true :=
  ltS65_sp14_ok_s0 <|
  ltS65_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
