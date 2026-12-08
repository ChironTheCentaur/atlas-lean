/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem0Core

/-!
# Single Spin Chunk 3 for `[0.501828125, 0.50225] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1rem0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem0_sp8_0 :
    ltS1rem0_boxOk 8 ⟨1152, 1153, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_1 :
    ltS1rem0_boxOk 8 ⟨1153, 1154, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_2 :
    ltS1rem0_boxOk 8 ⟨1154, 1155, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_3 :
    ltS1rem0_boxOk 8 ⟨1155, 1156, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_4 :
    ltS1rem0_boxOk 8 ⟨1156, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_5 :
    ltS1rem0_boxOk 8 ⟨1157, 1158, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_6 :
    ltS1rem0_boxOk 8 ⟨1158, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_7 :
    ltS1rem0_boxOk 8 ⟨1159, 1160, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_8 :
    ltS1rem0_boxOk 8 ⟨580, 581, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_9 :
    ltS1rem0_boxOk 8 ⟨581, 582, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_10 :
    ltS1rem0_boxOk 8 ⟨582, 583, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_11 :
    ltS1rem0_boxOk 8 ⟨583, 584, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_12 :
    ltS1rem0_boxOk 8 ⟨584, 585, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_13 :
    ltS1rem0_boxOk 8 ⟨585, 586, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_14 :
    ltS1rem0_boxOk 8 ⟨586, 587, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_15 :
    ltS1rem0_boxOk 8 ⟨587, 588, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_16 :
    ltS1rem0_boxOk 8 ⟨588, 589, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_17 :
    ltS1rem0_boxOk 8 ⟨589, 590, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_18 :
    ltS1rem0_boxOk 8 ⟨590, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_19 :
    ltS1rem0_boxOk 8 ⟨591, 592, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_20 :
    ltS1rem0_boxOk 8 ⟨592, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_21 :
    ltS1rem0_boxOk 8 ⟨593, 594, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_22 :
    ltS1rem0_boxOk 8 ⟨594, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_23 :
    ltS1rem0_boxOk 8 ⟨595, 597, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_24 :
    ltS1rem0_boxOk 8 ⟨597, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_25 :
    ltS1rem0_boxOk 8 ⟨599, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_26 :
    ltS1rem0_boxOk 8 ⟨601, 603, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_27 :
    ltS1rem0_boxOk 8 ⟨603, 605, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_28 :
    ltS1rem0_boxOk 8 ⟨605, 607, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_29 :
    ltS1rem0_boxOk 8 ⟨607, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_30 :
    ltS1rem0_boxOk 8 ⟨609, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_31 :
    ltS1rem0_boxOk 8 ⟨611, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_32 :
    ltS1rem0_boxOk 8 ⟨613, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_33 :
    ltS1rem0_boxOk 8 ⟨615, 617, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_34 :
    ltS1rem0_boxOk 8 ⟨617, 619, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_35 :
    ltS1rem0_boxOk 8 ⟨619, 621, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_36 :
    ltS1rem0_boxOk 8 ⟨621, 623, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_37 :
    ltS1rem0_boxOk 8 ⟨623, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_38 :
    ltS1rem0_boxOk 8 ⟨625, 629, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_39 :
    ltS1rem0_boxOk 8 ⟨629, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_40 :
    ltS1rem0_boxOk 8 ⟨633, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_41 :
    ltS1rem0_boxOk 8 ⟨637, 641, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_42 :
    ltS1rem0_boxOk 8 ⟨641, 645, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_43 :
    ltS1rem0_boxOk 8 ⟨645, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_44 :
    ltS1rem0_boxOk 8 ⟨649, 653, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_45 :
    ltS1rem0_boxOk 8 ⟨653, 657, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_46 :
    ltS1rem0_boxOk 8 ⟨657, 661, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_47 :
    ltS1rem0_boxOk 8 ⟨661, 665, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_48 :
    ltS1rem0_boxOk 8 ⟨665, 669, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_49 :
    ltS1rem0_boxOk 8 ⟨669, 673, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_50 :
    ltS1rem0_boxOk 8 ⟨673, 677, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_51 :
    ltS1rem0_boxOk 8 ⟨677, 681, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_52 :
    ltS1rem0_boxOk 8 ⟨681, 685, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_53 :
    ltS1rem0_boxOk 8 ⟨685, 689, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_54 :
    ltS1rem0_boxOk 8 ⟨689, 697, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_55 :
    ltS1rem0_boxOk 8 ⟨697, 705, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_56 :
    ltS1rem0_boxOk 8 ⟨705, 713, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_57 :
    ltS1rem0_boxOk 8 ⟨713, 721, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_58 :
    ltS1rem0_boxOk 8 ⟨721, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_59 :
    ltS1rem0_boxOk 8 ⟨729, 737, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_60 :
    ltS1rem0_boxOk 8 ⟨737, 745, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_61 :
    ltS1rem0_boxOk 8 ⟨745, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_62 :
    ltS1rem0_boxOk 8 ⟨753, 761, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_63 :
    ltS1rem0_boxOk 8 ⟨761, 769, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_64 :
    ltS1rem0_boxOk 8 ⟨769, 777, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_65 :
    ltS1rem0_boxOk 8 ⟨777, 785, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_66 :
    ltS1rem0_boxOk 8 ⟨785, 793, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_67 :
    ltS1rem0_boxOk 8 ⟨793, 801, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_68 :
    ltS1rem0_boxOk 8 ⟨801, 809, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_69 :
    ltS1rem0_boxOk 8 ⟨809, 817, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_70 :
    ltS1rem0_boxOk 8 ⟨817, 833, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_71 :
    ltS1rem0_boxOk 8 ⟨833, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_72 :
    ltS1rem0_boxOk 8 ⟨849, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_73 :
    ltS1rem0_boxOk 8 ⟨865, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_74 :
    ltS1rem0_boxOk 8 ⟨881, 897, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_75 :
    ltS1rem0_boxOk 8 ⟨897, 913, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_76 :
    ltS1rem0_boxOk 8 ⟨913, 929, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_77 :
    ltS1rem0_boxOk 8 ⟨929, 945, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_78 :
    ltS1rem0_boxOk 8 ⟨945, 961, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_79 :
    ltS1rem0_boxOk 8 ⟨961, 977, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_80 :
    ltS1rem0_boxOk 8 ⟨977, 993, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_81 :
    ltS1rem0_boxOk 8 ⟨993, 1009, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_82 :
    ltS1rem0_boxOk 8 ⟨1009, 1025, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_83 :
    ltS1rem0_boxOk 8 ⟨1025, 1057, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_84 :
    ltS1rem0_boxOk 8 ⟨1057, 1089, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_85 :
    ltS1rem0_boxOk 8 ⟨1089, 1121, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_86 :
    ltS1rem0_boxOk 8 ⟨1121, 1153, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_87 :
    ltS1rem0_boxOk 8 ⟨1153, 1185, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_88 :
    ltS1rem0_boxOk 8 ⟨1185, 1217, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_89 :
    ltS1rem0_boxOk 8 ⟨1217, 1249, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_90 :
    ltS1rem0_boxOk 8 ⟨1249, 1281, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_91 :
    ltS1rem0_boxOk 8 ⟨1281, 1313, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_92 :
    ltS1rem0_boxOk 8 ⟨1313, 1345, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_93 :
    ltS1rem0_boxOk 8 ⟨1345, 1377, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_94 :
    ltS1rem0_boxOk 8 ⟨1377, 1441, 64, 20, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_95 :
    ltS1rem0_boxOk 8 ⟨1441, 1505, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_96 :
    ltS1rem0_boxOk 8 ⟨1505, 1569, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_97 :
    ltS1rem0_boxOk 8 ⟨1569, 1633, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_98 :
    ltS1rem0_boxOk 8 ⟨1633, 1697, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_99 :
    ltS1rem0_boxOk 8 ⟨1697, 1761, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_100 :
    ltS1rem0_boxOk 8 ⟨1761, 1825, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_101 :
    ltS1rem0_boxOk 8 ⟨1825, 1889, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_102 :
    ltS1rem0_boxOk 8 ⟨1889, 1953, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_103 :
    ltS1rem0_boxOk 8 ⟨1953, 2017, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_104 :
    ltS1rem0_boxOk 8 ⟨2017, 2145, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_105 :
    ltS1rem0_boxOk 8 ⟨2145, 2273, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_106 :
    ltS1rem0_boxOk 8 ⟨2273, 2401, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_107 :
    ltS1rem0_boxOk 8 ⟨2401, 2529, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_108 :
    ltS1rem0_boxOk 8 ⟨2529, 2657, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_109 :
    ltS1rem0_boxOk 8 ⟨2657, 2785, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_110 :
    ltS1rem0_boxOk 8 ⟨2785, 2913, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_111 :
    ltS1rem0_boxOk 8 ⟨2913, 3041, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_112 :
    ltS1rem0_boxOk 8 ⟨3041, 3169, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_113 :
    ltS1rem0_boxOk 8 ⟨3169, 3425, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_114 :
    ltS1rem0_boxOk 8 ⟨6850, 7265, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_115 :
    ltS1rem0_boxOk 8 ⟨7265, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      8 60 1
      737 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      8 60 1
      9 1 (ltS1rem0_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_59 <|
  hr
private theorem ltS1rem0_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      8 60 1
      737 64 ltS1rem0_sp8_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp8_115 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem0_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      8 60 1
      9 1 ltS1rem0_sp8_boxes = true :=
  ltS1rem0_sp8_ok_s0 <|
  ltS1rem0_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
