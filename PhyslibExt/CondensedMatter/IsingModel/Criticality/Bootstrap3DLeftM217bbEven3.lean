/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bbCore

/-!
# Mixed Even Continuum Chunk 3 for `[0.5045, 0.5060] x [1.186875, 1.1900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `lm217bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217bb_ev6_0 :
    lm217bb_evBoxOk 6 ⟨448, 449, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_1 :
    lm217bb_evBoxOk 6 ⟨449, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_2 :
    lm217bb_evBoxOk 6 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_3 :
    lm217bb_evBoxOk 6 ⟨453, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_4 :
    lm217bb_evBoxOk 6 ⟨455, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_5 :
    lm217bb_evBoxOk 6 ⟨457, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_6 :
    lm217bb_evBoxOk 6 ⟨459, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_7 :
    lm217bb_evBoxOk 6 ⟨461, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_8 :
    lm217bb_evBoxOk 6 ⟨463, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_9 :
    lm217bb_evBoxOk 6 ⟨465, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_10 :
    lm217bb_evBoxOk 6 ⟨467, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_11 :
    lm217bb_evBoxOk 6 ⟨469, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_12 :
    lm217bb_evBoxOk 6 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_13 :
    lm217bb_evBoxOk 6 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_14 :
    lm217bb_evBoxOk 6 ⟨475, 477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_15 :
    lm217bb_evBoxOk 6 ⟨477, 479, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_16 :
    lm217bb_evBoxOk 6 ⟨479, 481, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_17 :
    lm217bb_evBoxOk 6 ⟨481, 483, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_18 :
    lm217bb_evBoxOk 6 ⟨483, 485, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_19 :
    lm217bb_evBoxOk 6 ⟨485, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_20 :
    lm217bb_evBoxOk 6 ⟨487, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_21 :
    lm217bb_evBoxOk 6 ⟨489, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_22 :
    lm217bb_evBoxOk 6 ⟨491, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_23 :
    lm217bb_evBoxOk 6 ⟨493, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_24 :
    lm217bb_evBoxOk 6 ⟨495, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_25 :
    lm217bb_evBoxOk 6 ⟨497, 501, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_26 :
    lm217bb_evBoxOk 6 ⟨501, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_27 :
    lm217bb_evBoxOk 6 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_28 :
    lm217bb_evBoxOk 6 ⟨509, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_29 :
    lm217bb_evBoxOk 6 ⟨513, 517, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_30 :
    lm217bb_evBoxOk 6 ⟨517, 521, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_31 :
    lm217bb_evBoxOk 6 ⟨521, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_32 :
    lm217bb_evBoxOk 6 ⟨525, 529, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_33 :
    lm217bb_evBoxOk 6 ⟨529, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_34 :
    lm217bb_evBoxOk 6 ⟨533, 537, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_35 :
    lm217bb_evBoxOk 6 ⟨537, 541, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_36 :
    lm217bb_evBoxOk 6 ⟨541, 545, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_37 :
    lm217bb_evBoxOk 6 ⟨545, 549, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_38 :
    lm217bb_evBoxOk 6 ⟨549, 557, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_39 :
    lm217bb_evBoxOk 6 ⟨557, 565, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_40 :
    lm217bb_evBoxOk 6 ⟨565, 573, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_41 :
    lm217bb_evBoxOk 6 ⟨573, 581, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_42 :
    lm217bb_evBoxOk 6 ⟨581, 589, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_43 :
    lm217bb_evBoxOk 6 ⟨589, 597, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_44 :
    lm217bb_evBoxOk 6 ⟨597, 605, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_45 :
    lm217bb_evBoxOk 6 ⟨605, 613, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_46 :
    lm217bb_evBoxOk 6 ⟨613, 621, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_47 :
    lm217bb_evBoxOk 6 ⟨621, 629, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_48 :
    lm217bb_evBoxOk 6 ⟨629, 637, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_49 :
    lm217bb_evBoxOk 6 ⟨637, 645, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_50 :
    lm217bb_evBoxOk 6 ⟨645, 653, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_51 :
    lm217bb_evBoxOk 6 ⟨653, 661, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_52 :
    lm217bb_evBoxOk 6 ⟨661, 669, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_53 :
    lm217bb_evBoxOk 6 ⟨669, 677, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_54 :
    lm217bb_evBoxOk 6 ⟨677, 685, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_55 :
    lm217bb_evBoxOk 6 ⟨685, 693, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_56 :
    lm217bb_evBoxOk 6 ⟨693, 709, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_57 :
    lm217bb_evBoxOk 6 ⟨709, 725, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_58 :
    lm217bb_evBoxOk 6 ⟨725, 741, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_59 :
    lm217bb_evBoxOk 6 ⟨741, 757, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_60 :
    lm217bb_evBoxOk 6 ⟨757, 773, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_61 :
    lm217bb_evBoxOk 6 ⟨773, 789, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_62 :
    lm217bb_evBoxOk 6 ⟨789, 805, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_63 :
    lm217bb_evBoxOk 6 ⟨805, 821, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_64 :
    lm217bb_evBoxOk 6 ⟨821, 837, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_65 :
    lm217bb_evBoxOk 6 ⟨837, 853, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_66 :
    lm217bb_evBoxOk 6 ⟨853, 869, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_67 :
    lm217bb_evBoxOk 6 ⟨869, 885, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_68 :
    lm217bb_evBoxOk 6 ⟨885, 901, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_69 :
    lm217bb_evBoxOk 6 ⟨901, 917, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_70 :
    lm217bb_evBoxOk 6 ⟨917, 933, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_71 :
    lm217bb_evBoxOk 6 ⟨933, 949, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_72 :
    lm217bb_evBoxOk 6 ⟨949, 965, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_73 :
    lm217bb_evBoxOk 6 ⟨965, 997, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_74 :
    lm217bb_evBoxOk 6 ⟨997, 1029, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_75 :
    lm217bb_evBoxOk 6 ⟨1029, 1061, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_76 :
    lm217bb_evBoxOk 6 ⟨1061, 1093, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_77 :
    lm217bb_evBoxOk 6 ⟨1093, 1125, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_78 :
    lm217bb_evBoxOk 6 ⟨1125, 1157, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_79 :
    lm217bb_evBoxOk 6 ⟨1157, 1189, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_80 :
    lm217bb_evBoxOk 6 ⟨1189, 1221, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_81 :
    lm217bb_evBoxOk 6 ⟨1221, 1253, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_82 :
    lm217bb_evBoxOk 6 ⟨1253, 1285, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_83 :
    lm217bb_evBoxOk 6 ⟨1285, 1317, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_84 :
    lm217bb_evBoxOk 6 ⟨1317, 1349, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_85 :
    lm217bb_evBoxOk 6 ⟨1349, 1381, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_86 :
    lm217bb_evBoxOk 6 ⟨1381, 1413, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_87 :
    lm217bb_evBoxOk 6 ⟨1413, 1445, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_88 :
    lm217bb_evBoxOk 6 ⟨1445, 1477, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_89 :
    lm217bb_evBoxOk 6 ⟨1477, 1541, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_90 :
    lm217bb_evBoxOk 6 ⟨1541, 1605, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_91 :
    lm217bb_evBoxOk 6 ⟨1605, 1669, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_92 :
    lm217bb_evBoxOk 6 ⟨1669, 1733, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_93 :
    lm217bb_evBoxOk 6 ⟨1733, 1797, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_94 :
    lm217bb_evBoxOk 6 ⟨1797, 1861, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_95 :
    lm217bb_evBoxOk 6 ⟨1861, 1925, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_96 :
    lm217bb_evBoxOk 6 ⟨1925, 1989, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_97 :
    lm217bb_evBoxOk 6 ⟨1989, 2053, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_98 :
    lm217bb_evBoxOk 6 ⟨2053, 2117, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_99 :
    lm217bb_evBoxOk 6 ⟨2117, 2181, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_100 :
    lm217bb_evBoxOk 6 ⟨2181, 2245, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_101 :
    lm217bb_evBoxOk 6 ⟨2245, 2309, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_102 :
    lm217bb_evBoxOk 6 ⟨2309, 2373, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_103 :
    lm217bb_evBoxOk 6 ⟨2373, 2437, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_104 :
    lm217bb_evBoxOk 6 ⟨4874, 4997, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_105 :
    lm217bb_evBoxOk 6 ⟨4997, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm217bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_m11 lm217bb_m12 lm217bb_m22
      lm217bb_m11Col lm217bb_m12Col lm217bb_m22Col
      lm217bb_hsI lm217bb_hσI lm217bb_heI
      6 40 1
      757 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_m11 lm217bb_m12 lm217bb_m22
      lm217bb_m11Col lm217bb_m12Col lm217bb_m22Col
      lm217bb_hsI lm217bb_hσI lm217bb_heI
      6 40 1
      7 1 (lm217bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_59 <|
  hr
private theorem lm217bb_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_m11 lm217bb_m12 lm217bb_m22
      lm217bb_m11Col lm217bb_m12Col lm217bb_m22Col
      lm217bb_hsI lm217bb_hσI lm217bb_heI
      6 40 1
      757 64 lm217bb_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217bb_ev6_105 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm217bb_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217bb_m11 lm217bb_m12 lm217bb_m22
      lm217bb_m11Col lm217bb_m12Col lm217bb_m22Col
      lm217bb_hsI lm217bb_hσI lm217bb_heI
      6 40 1
      7 1 lm217bb_ev6_boxes = true :=
  lm217bb_ev6_ok_s0 <|
  lm217bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
