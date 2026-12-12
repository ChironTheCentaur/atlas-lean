/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Even Chunk 3 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_ev6_0 :
    m4hi_11ba_evBoxOk 6 ⟨448, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_1 :
    m4hi_11ba_evBoxOk 6 ⟨449, 451, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_2 :
    m4hi_11ba_evBoxOk 6 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_3 :
    m4hi_11ba_evBoxOk 6 ⟨453, 455, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_4 :
    m4hi_11ba_evBoxOk 6 ⟨455, 457, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_5 :
    m4hi_11ba_evBoxOk 6 ⟨457, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_6 :
    m4hi_11ba_evBoxOk 6 ⟨459, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_7 :
    m4hi_11ba_evBoxOk 6 ⟨461, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_8 :
    m4hi_11ba_evBoxOk 6 ⟨463, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_9 :
    m4hi_11ba_evBoxOk 6 ⟨465, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_10 :
    m4hi_11ba_evBoxOk 6 ⟨467, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_11 :
    m4hi_11ba_evBoxOk 6 ⟨469, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_12 :
    m4hi_11ba_evBoxOk 6 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_13 :
    m4hi_11ba_evBoxOk 6 ⟨473, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_14 :
    m4hi_11ba_evBoxOk 6 ⟨475, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_15 :
    m4hi_11ba_evBoxOk 6 ⟨477, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_16 :
    m4hi_11ba_evBoxOk 6 ⟨479, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_17 :
    m4hi_11ba_evBoxOk 6 ⟨481, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_18 :
    m4hi_11ba_evBoxOk 6 ⟨483, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_19 :
    m4hi_11ba_evBoxOk 6 ⟨485, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_20 :
    m4hi_11ba_evBoxOk 6 ⟨487, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_21 :
    m4hi_11ba_evBoxOk 6 ⟨489, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_22 :
    m4hi_11ba_evBoxOk 6 ⟨491, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_23 :
    m4hi_11ba_evBoxOk 6 ⟨493, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_24 :
    m4hi_11ba_evBoxOk 6 ⟨495, 499, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_25 :
    m4hi_11ba_evBoxOk 6 ⟨499, 503, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_26 :
    m4hi_11ba_evBoxOk 6 ⟨503, 507, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_27 :
    m4hi_11ba_evBoxOk 6 ⟨507, 511, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_28 :
    m4hi_11ba_evBoxOk 6 ⟨511, 515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_29 :
    m4hi_11ba_evBoxOk 6 ⟨515, 519, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_30 :
    m4hi_11ba_evBoxOk 6 ⟨519, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_31 :
    m4hi_11ba_evBoxOk 6 ⟨523, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_32 :
    m4hi_11ba_evBoxOk 6 ⟨527, 531, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_33 :
    m4hi_11ba_evBoxOk 6 ⟨531, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_34 :
    m4hi_11ba_evBoxOk 6 ⟨535, 539, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_35 :
    m4hi_11ba_evBoxOk 6 ⟨539, 543, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_36 :
    m4hi_11ba_evBoxOk 6 ⟨543, 547, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_37 :
    m4hi_11ba_evBoxOk 6 ⟨547, 551, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_38 :
    m4hi_11ba_evBoxOk 6 ⟨551, 555, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_39 :
    m4hi_11ba_evBoxOk 6 ⟨555, 559, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_40 :
    m4hi_11ba_evBoxOk 6 ⟨559, 563, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_41 :
    m4hi_11ba_evBoxOk 6 ⟨563, 571, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_42 :
    m4hi_11ba_evBoxOk 6 ⟨571, 579, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_43 :
    m4hi_11ba_evBoxOk 6 ⟨579, 587, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_44 :
    m4hi_11ba_evBoxOk 6 ⟨587, 595, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_45 :
    m4hi_11ba_evBoxOk 6 ⟨595, 603, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_46 :
    m4hi_11ba_evBoxOk 6 ⟨603, 611, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_47 :
    m4hi_11ba_evBoxOk 6 ⟨611, 619, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_48 :
    m4hi_11ba_evBoxOk 6 ⟨619, 627, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_49 :
    m4hi_11ba_evBoxOk 6 ⟨627, 635, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_50 :
    m4hi_11ba_evBoxOk 6 ⟨635, 643, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_51 :
    m4hi_11ba_evBoxOk 6 ⟨643, 651, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_52 :
    m4hi_11ba_evBoxOk 6 ⟨651, 659, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_53 :
    m4hi_11ba_evBoxOk 6 ⟨659, 675, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_54 :
    m4hi_11ba_evBoxOk 6 ⟨675, 691, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_55 :
    m4hi_11ba_evBoxOk 6 ⟨691, 707, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_56 :
    m4hi_11ba_evBoxOk 6 ⟨707, 723, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_57 :
    m4hi_11ba_evBoxOk 6 ⟨723, 739, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_58 :
    m4hi_11ba_evBoxOk 6 ⟨739, 755, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_59 :
    m4hi_11ba_evBoxOk 6 ⟨755, 771, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_60 :
    m4hi_11ba_evBoxOk 6 ⟨771, 787, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_61 :
    m4hi_11ba_evBoxOk 6 ⟨787, 803, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_62 :
    m4hi_11ba_evBoxOk 6 ⟨803, 819, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_63 :
    m4hi_11ba_evBoxOk 6 ⟨819, 835, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_64 :
    m4hi_11ba_evBoxOk 6 ⟨835, 851, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_65 :
    m4hi_11ba_evBoxOk 6 ⟨851, 867, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_66 :
    m4hi_11ba_evBoxOk 6 ⟨867, 899, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_67 :
    m4hi_11ba_evBoxOk 6 ⟨899, 931, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_68 :
    m4hi_11ba_evBoxOk 6 ⟨931, 963, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_69 :
    m4hi_11ba_evBoxOk 6 ⟨963, 995, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_70 :
    m4hi_11ba_evBoxOk 6 ⟨995, 1027, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_71 :
    m4hi_11ba_evBoxOk 6 ⟨1027, 1059, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_72 :
    m4hi_11ba_evBoxOk 6 ⟨1059, 1091, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_73 :
    m4hi_11ba_evBoxOk 6 ⟨1091, 1123, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_74 :
    m4hi_11ba_evBoxOk 6 ⟨1123, 1155, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_75 :
    m4hi_11ba_evBoxOk 6 ⟨1155, 1187, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_76 :
    m4hi_11ba_evBoxOk 6 ⟨1187, 1219, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_77 :
    m4hi_11ba_evBoxOk 6 ⟨1219, 1251, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_78 :
    m4hi_11ba_evBoxOk 6 ⟨1251, 1283, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_79 :
    m4hi_11ba_evBoxOk 6 ⟨1283, 1315, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_80 :
    m4hi_11ba_evBoxOk 6 ⟨1315, 1347, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_81 :
    m4hi_11ba_evBoxOk 6 ⟨1347, 1411, 64, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_82 :
    m4hi_11ba_evBoxOk 6 ⟨1411, 1475, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_83 :
    m4hi_11ba_evBoxOk 6 ⟨1475, 1539, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_84 :
    m4hi_11ba_evBoxOk 6 ⟨1539, 1603, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_85 :
    m4hi_11ba_evBoxOk 6 ⟨1603, 1667, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_86 :
    m4hi_11ba_evBoxOk 6 ⟨1667, 1731, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_87 :
    m4hi_11ba_evBoxOk 6 ⟨1731, 1795, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_88 :
    m4hi_11ba_evBoxOk 6 ⟨1795, 1859, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_89 :
    m4hi_11ba_evBoxOk 6 ⟨1859, 1923, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_90 :
    m4hi_11ba_evBoxOk 6 ⟨1923, 1987, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_91 :
    m4hi_11ba_evBoxOk 6 ⟨1987, 2051, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_92 :
    m4hi_11ba_evBoxOk 6 ⟨2051, 2115, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_93 :
    m4hi_11ba_evBoxOk 6 ⟨2115, 2179, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_94 :
    m4hi_11ba_evBoxOk 6 ⟨2179, 2243, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_95 :
    m4hi_11ba_evBoxOk 6 ⟨2243, 2307, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_96 :
    m4hi_11ba_evBoxOk 6 ⟨2307, 2371, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_97 :
    m4hi_11ba_evBoxOk 6 ⟨2371, 2435, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_98 :
    m4hi_11ba_evBoxOk 6 ⟨2435, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      6 40 1
      771 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      6 40 1
      7 1 (m4hi_11ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_59 <|
  hr
private theorem m4hi_11ba_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      6 40 1
      771 64 m4hi_11ba_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_ev6_98 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_11ba_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_m11 m4hi_11ba_m12 m4hi_11ba_m22
      m4hi_11ba_m11Col m4hi_11ba_m12Col m4hi_11ba_m22Col
      m4hi_11ba_hsI m4hi_11ba_hσI m4hi_11ba_heI
      6 40 1
      7 1 m4hi_11ba_ev6_boxes = true :=
  m4hi_11ba_ev6_ok_s0 <|
  m4hi_11ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
