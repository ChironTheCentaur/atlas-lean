/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17bbCore

/-!
# Mixed Even Chunk 3 for `[0.5105,0.512]x[1.2375,1.24]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m5a_17bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17bb_ev6_0 :
    m5a_17bb_evBoxOk 6 ⟨448, 449, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_1 :
    m5a_17bb_evBoxOk 6 ⟨449, 451, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_2 :
    m5a_17bb_evBoxOk 6 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_3 :
    m5a_17bb_evBoxOk 6 ⟨453, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_4 :
    m5a_17bb_evBoxOk 6 ⟨455, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_5 :
    m5a_17bb_evBoxOk 6 ⟨457, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_6 :
    m5a_17bb_evBoxOk 6 ⟨459, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_7 :
    m5a_17bb_evBoxOk 6 ⟨461, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_8 :
    m5a_17bb_evBoxOk 6 ⟨463, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_9 :
    m5a_17bb_evBoxOk 6 ⟨465, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_10 :
    m5a_17bb_evBoxOk 6 ⟨467, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_11 :
    m5a_17bb_evBoxOk 6 ⟨469, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_12 :
    m5a_17bb_evBoxOk 6 ⟨471, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_13 :
    m5a_17bb_evBoxOk 6 ⟨473, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_14 :
    m5a_17bb_evBoxOk 6 ⟨475, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_15 :
    m5a_17bb_evBoxOk 6 ⟨477, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_16 :
    m5a_17bb_evBoxOk 6 ⟨479, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_17 :
    m5a_17bb_evBoxOk 6 ⟨481, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_18 :
    m5a_17bb_evBoxOk 6 ⟨483, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_19 :
    m5a_17bb_evBoxOk 6 ⟨485, 487, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_20 :
    m5a_17bb_evBoxOk 6 ⟨487, 489, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_21 :
    m5a_17bb_evBoxOk 6 ⟨489, 491, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_22 :
    m5a_17bb_evBoxOk 6 ⟨491, 493, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_23 :
    m5a_17bb_evBoxOk 6 ⟨493, 495, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_24 :
    m5a_17bb_evBoxOk 6 ⟨495, 497, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_25 :
    m5a_17bb_evBoxOk 6 ⟨497, 499, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_26 :
    m5a_17bb_evBoxOk 6 ⟨499, 501, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_27 :
    m5a_17bb_evBoxOk 6 ⟨501, 503, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_28 :
    m5a_17bb_evBoxOk 6 ⟨503, 505, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_29 :
    m5a_17bb_evBoxOk 6 ⟨505, 507, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_30 :
    m5a_17bb_evBoxOk 6 ⟨507, 509, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_31 :
    m5a_17bb_evBoxOk 6 ⟨509, 511, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_32 :
    m5a_17bb_evBoxOk 6 ⟨511, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_33 :
    m5a_17bb_evBoxOk 6 ⟨513, 515, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_34 :
    m5a_17bb_evBoxOk 6 ⟨515, 517, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_35 :
    m5a_17bb_evBoxOk 6 ⟨517, 519, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_36 :
    m5a_17bb_evBoxOk 6 ⟨519, 521, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_37 :
    m5a_17bb_evBoxOk 6 ⟨521, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_38 :
    m5a_17bb_evBoxOk 6 ⟨523, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_39 :
    m5a_17bb_evBoxOk 6 ⟨525, 529, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_40 :
    m5a_17bb_evBoxOk 6 ⟨529, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_41 :
    m5a_17bb_evBoxOk 6 ⟨533, 537, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_42 :
    m5a_17bb_evBoxOk 6 ⟨537, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_43 :
    m5a_17bb_evBoxOk 6 ⟨541, 545, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_44 :
    m5a_17bb_evBoxOk 6 ⟨545, 549, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_45 :
    m5a_17bb_evBoxOk 6 ⟨549, 553, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_46 :
    m5a_17bb_evBoxOk 6 ⟨553, 557, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_47 :
    m5a_17bb_evBoxOk 6 ⟨557, 561, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_48 :
    m5a_17bb_evBoxOk 6 ⟨561, 565, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_49 :
    m5a_17bb_evBoxOk 6 ⟨565, 569, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_50 :
    m5a_17bb_evBoxOk 6 ⟨569, 573, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_51 :
    m5a_17bb_evBoxOk 6 ⟨573, 581, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_52 :
    m5a_17bb_evBoxOk 6 ⟨581, 589, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_53 :
    m5a_17bb_evBoxOk 6 ⟨589, 597, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_54 :
    m5a_17bb_evBoxOk 6 ⟨597, 605, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_55 :
    m5a_17bb_evBoxOk 6 ⟨605, 613, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_56 :
    m5a_17bb_evBoxOk 6 ⟨613, 621, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_57 :
    m5a_17bb_evBoxOk 6 ⟨621, 629, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_58 :
    m5a_17bb_evBoxOk 6 ⟨629, 637, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_59 :
    m5a_17bb_evBoxOk 6 ⟨637, 645, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_60 :
    m5a_17bb_evBoxOk 6 ⟨645, 653, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_61 :
    m5a_17bb_evBoxOk 6 ⟨653, 661, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_62 :
    m5a_17bb_evBoxOk 6 ⟨661, 669, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_63 :
    m5a_17bb_evBoxOk 6 ⟨669, 685, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_64 :
    m5a_17bb_evBoxOk 6 ⟨685, 701, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_65 :
    m5a_17bb_evBoxOk 6 ⟨701, 717, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_66 :
    m5a_17bb_evBoxOk 6 ⟨717, 733, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_67 :
    m5a_17bb_evBoxOk 6 ⟨733, 749, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_68 :
    m5a_17bb_evBoxOk 6 ⟨749, 765, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_69 :
    m5a_17bb_evBoxOk 6 ⟨765, 781, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_70 :
    m5a_17bb_evBoxOk 6 ⟨781, 797, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_71 :
    m5a_17bb_evBoxOk 6 ⟨797, 813, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_72 :
    m5a_17bb_evBoxOk 6 ⟨813, 829, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_73 :
    m5a_17bb_evBoxOk 6 ⟨829, 845, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_74 :
    m5a_17bb_evBoxOk 6 ⟨845, 861, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_75 :
    m5a_17bb_evBoxOk 6 ⟨861, 877, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_76 :
    m5a_17bb_evBoxOk 6 ⟨877, 893, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_77 :
    m5a_17bb_evBoxOk 6 ⟨893, 925, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_78 :
    m5a_17bb_evBoxOk 6 ⟨925, 957, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_79 :
    m5a_17bb_evBoxOk 6 ⟨957, 989, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_80 :
    m5a_17bb_evBoxOk 6 ⟨989, 1021, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_81 :
    m5a_17bb_evBoxOk 6 ⟨1021, 1053, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_82 :
    m5a_17bb_evBoxOk 6 ⟨1053, 1085, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_83 :
    m5a_17bb_evBoxOk 6 ⟨1085, 1117, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_84 :
    m5a_17bb_evBoxOk 6 ⟨1117, 1149, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_85 :
    m5a_17bb_evBoxOk 6 ⟨1149, 1181, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_86 :
    m5a_17bb_evBoxOk 6 ⟨1181, 1213, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_87 :
    m5a_17bb_evBoxOk 6 ⟨1213, 1245, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_88 :
    m5a_17bb_evBoxOk 6 ⟨1245, 1277, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_89 :
    m5a_17bb_evBoxOk 6 ⟨1277, 1309, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_90 :
    m5a_17bb_evBoxOk 6 ⟨1309, 1341, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_91 :
    m5a_17bb_evBoxOk 6 ⟨1341, 1373, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_92 :
    m5a_17bb_evBoxOk 6 ⟨1373, 1437, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_93 :
    m5a_17bb_evBoxOk 6 ⟨1437, 1501, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_94 :
    m5a_17bb_evBoxOk 6 ⟨1501, 1565, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_95 :
    m5a_17bb_evBoxOk 6 ⟨1565, 1629, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_96 :
    m5a_17bb_evBoxOk 6 ⟨1629, 1693, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_97 :
    m5a_17bb_evBoxOk 6 ⟨1693, 1757, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_98 :
    m5a_17bb_evBoxOk 6 ⟨1757, 1821, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_99 :
    m5a_17bb_evBoxOk 6 ⟨1821, 1885, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_100 :
    m5a_17bb_evBoxOk 6 ⟨1885, 1949, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_101 :
    m5a_17bb_evBoxOk 6 ⟨1949, 2013, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_102 :
    m5a_17bb_evBoxOk 6 ⟨2013, 2077, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_103 :
    m5a_17bb_evBoxOk 6 ⟨2077, 2141, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_104 :
    m5a_17bb_evBoxOk 6 ⟨2141, 2205, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_105 :
    m5a_17bb_evBoxOk 6 ⟨2205, 2269, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_106 :
    m5a_17bb_evBoxOk 6 ⟨2269, 2333, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_107 :
    m5a_17bb_evBoxOk 6 ⟨2333, 2397, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_108 :
    m5a_17bb_evBoxOk 6 ⟨2397, 2525, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_109 :
    m5a_17bb_evBoxOk 6 ⟨2525, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      6 40 1
      645 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      6 40 1
      7 1 (m5a_17bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_59 <|
  hr
private theorem m5a_17bb_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      6 40 1
      645 64 m5a_17bb_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev6_109 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_17bb_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      6 40 1
      7 1 m5a_17bb_ev6_boxes = true :=
  m5a_17bb_ev6_ok_s0 <|
  m5a_17bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
