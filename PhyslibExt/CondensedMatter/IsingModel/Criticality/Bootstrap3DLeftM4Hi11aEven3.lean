/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11aCore

/-!
# Mixed Even Chunk 3 for `[0.5085,0.509]x[1.2625,1.26625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4hi_11a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11a_ev6_0 :
    m4hi_11a_evBoxOk 6 ⟨448, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_1 :
    m4hi_11a_evBoxOk 6 ⟨449, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_2 :
    m4hi_11a_evBoxOk 6 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_3 :
    m4hi_11a_evBoxOk 6 ⟨453, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_4 :
    m4hi_11a_evBoxOk 6 ⟨455, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_5 :
    m4hi_11a_evBoxOk 6 ⟨457, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_6 :
    m4hi_11a_evBoxOk 6 ⟨459, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_7 :
    m4hi_11a_evBoxOk 6 ⟨461, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_8 :
    m4hi_11a_evBoxOk 6 ⟨463, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_9 :
    m4hi_11a_evBoxOk 6 ⟨465, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_10 :
    m4hi_11a_evBoxOk 6 ⟨467, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_11 :
    m4hi_11a_evBoxOk 6 ⟨469, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_12 :
    m4hi_11a_evBoxOk 6 ⟨471, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_13 :
    m4hi_11a_evBoxOk 6 ⟨473, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_14 :
    m4hi_11a_evBoxOk 6 ⟨475, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_15 :
    m4hi_11a_evBoxOk 6 ⟨477, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_16 :
    m4hi_11a_evBoxOk 6 ⟨479, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_17 :
    m4hi_11a_evBoxOk 6 ⟨481, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_18 :
    m4hi_11a_evBoxOk 6 ⟨483, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_19 :
    m4hi_11a_evBoxOk 6 ⟨485, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_20 :
    m4hi_11a_evBoxOk 6 ⟨487, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_21 :
    m4hi_11a_evBoxOk 6 ⟨489, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_22 :
    m4hi_11a_evBoxOk 6 ⟨491, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_23 :
    m4hi_11a_evBoxOk 6 ⟨493, 497, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_24 :
    m4hi_11a_evBoxOk 6 ⟨497, 501, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_25 :
    m4hi_11a_evBoxOk 6 ⟨501, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_26 :
    m4hi_11a_evBoxOk 6 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_27 :
    m4hi_11a_evBoxOk 6 ⟨509, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_28 :
    m4hi_11a_evBoxOk 6 ⟨513, 517, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_29 :
    m4hi_11a_evBoxOk 6 ⟨517, 521, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_30 :
    m4hi_11a_evBoxOk 6 ⟨521, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_31 :
    m4hi_11a_evBoxOk 6 ⟨525, 529, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_32 :
    m4hi_11a_evBoxOk 6 ⟨529, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_33 :
    m4hi_11a_evBoxOk 6 ⟨533, 537, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_34 :
    m4hi_11a_evBoxOk 6 ⟨537, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_35 :
    m4hi_11a_evBoxOk 6 ⟨541, 545, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_36 :
    m4hi_11a_evBoxOk 6 ⟨545, 549, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_37 :
    m4hi_11a_evBoxOk 6 ⟨549, 553, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_38 :
    m4hi_11a_evBoxOk 6 ⟨553, 557, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_39 :
    m4hi_11a_evBoxOk 6 ⟨557, 561, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_40 :
    m4hi_11a_evBoxOk 6 ⟨561, 569, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_41 :
    m4hi_11a_evBoxOk 6 ⟨569, 577, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_42 :
    m4hi_11a_evBoxOk 6 ⟨577, 585, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_43 :
    m4hi_11a_evBoxOk 6 ⟨585, 593, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_44 :
    m4hi_11a_evBoxOk 6 ⟨593, 601, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_45 :
    m4hi_11a_evBoxOk 6 ⟨601, 609, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_46 :
    m4hi_11a_evBoxOk 6 ⟨609, 617, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_47 :
    m4hi_11a_evBoxOk 6 ⟨617, 625, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_48 :
    m4hi_11a_evBoxOk 6 ⟨625, 633, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_49 :
    m4hi_11a_evBoxOk 6 ⟨633, 641, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_50 :
    m4hi_11a_evBoxOk 6 ⟨641, 649, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_51 :
    m4hi_11a_evBoxOk 6 ⟨649, 657, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_52 :
    m4hi_11a_evBoxOk 6 ⟨657, 673, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_53 :
    m4hi_11a_evBoxOk 6 ⟨673, 689, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_54 :
    m4hi_11a_evBoxOk 6 ⟨689, 705, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_55 :
    m4hi_11a_evBoxOk 6 ⟨705, 721, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_56 :
    m4hi_11a_evBoxOk 6 ⟨721, 737, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_57 :
    m4hi_11a_evBoxOk 6 ⟨737, 753, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_58 :
    m4hi_11a_evBoxOk 6 ⟨753, 769, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_59 :
    m4hi_11a_evBoxOk 6 ⟨769, 785, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_60 :
    m4hi_11a_evBoxOk 6 ⟨785, 801, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_61 :
    m4hi_11a_evBoxOk 6 ⟨801, 817, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_62 :
    m4hi_11a_evBoxOk 6 ⟨817, 833, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_63 :
    m4hi_11a_evBoxOk 6 ⟨833, 849, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_64 :
    m4hi_11a_evBoxOk 6 ⟨849, 865, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_65 :
    m4hi_11a_evBoxOk 6 ⟨865, 897, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_66 :
    m4hi_11a_evBoxOk 6 ⟨897, 929, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_67 :
    m4hi_11a_evBoxOk 6 ⟨929, 961, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_68 :
    m4hi_11a_evBoxOk 6 ⟨961, 993, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_69 :
    m4hi_11a_evBoxOk 6 ⟨993, 1025, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_70 :
    m4hi_11a_evBoxOk 6 ⟨1025, 1057, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_71 :
    m4hi_11a_evBoxOk 6 ⟨1057, 1089, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_72 :
    m4hi_11a_evBoxOk 6 ⟨1089, 1121, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_73 :
    m4hi_11a_evBoxOk 6 ⟨1121, 1153, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_74 :
    m4hi_11a_evBoxOk 6 ⟨1153, 1185, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_75 :
    m4hi_11a_evBoxOk 6 ⟨1185, 1217, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_76 :
    m4hi_11a_evBoxOk 6 ⟨1217, 1249, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_77 :
    m4hi_11a_evBoxOk 6 ⟨1249, 1281, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_78 :
    m4hi_11a_evBoxOk 6 ⟨1281, 1313, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_79 :
    m4hi_11a_evBoxOk 6 ⟨1313, 1345, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_80 :
    m4hi_11a_evBoxOk 6 ⟨1345, 1409, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_81 :
    m4hi_11a_evBoxOk 6 ⟨1409, 1473, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_82 :
    m4hi_11a_evBoxOk 6 ⟨1473, 1537, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_83 :
    m4hi_11a_evBoxOk 6 ⟨1537, 1601, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_84 :
    m4hi_11a_evBoxOk 6 ⟨1601, 1665, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_85 :
    m4hi_11a_evBoxOk 6 ⟨1665, 1729, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_86 :
    m4hi_11a_evBoxOk 6 ⟨1729, 1793, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_87 :
    m4hi_11a_evBoxOk 6 ⟨1793, 1857, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_88 :
    m4hi_11a_evBoxOk 6 ⟨1857, 1921, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_89 :
    m4hi_11a_evBoxOk 6 ⟨1921, 1985, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_90 :
    m4hi_11a_evBoxOk 6 ⟨1985, 2049, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_91 :
    m4hi_11a_evBoxOk 6 ⟨2049, 2113, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_92 :
    m4hi_11a_evBoxOk 6 ⟨2113, 2177, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_93 :
    m4hi_11a_evBoxOk 6 ⟨2177, 2241, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_94 :
    m4hi_11a_evBoxOk 6 ⟨2241, 2305, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_95 :
    m4hi_11a_evBoxOk 6 ⟨2305, 2369, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_96 :
    m4hi_11a_evBoxOk 6 ⟨2369, 2433, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_97 :
    m4hi_11a_evBoxOk 6 ⟨2433, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      6 40 1
      785 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      6 40 1
      7 1 (m4hi_11a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_59 <|
  hr
private theorem m4hi_11a_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      6 40 1
      785 64 m4hi_11a_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_ev6_97 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_11a_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_m11 m4hi_11a_m12 m4hi_11a_m22
      m4hi_11a_m11Col m4hi_11a_m12Col m4hi_11a_m22Col
      m4hi_11a_hsI m4hi_11a_hσI m4hi_11a_heI
      6 40 1
      7 1 m4hi_11a_ev6_boxes = true :=
  m4hi_11a_ev6_ok_s0 <|
  m4hi_11a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
