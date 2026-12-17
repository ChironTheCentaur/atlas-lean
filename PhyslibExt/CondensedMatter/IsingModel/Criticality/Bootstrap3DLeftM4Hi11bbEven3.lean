/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11bbCore

/-!
# Mixed Even Chunk 3 for `[0.5085,0.509]x[1.268125,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m4hi_11bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11bb_ev6_0 :
    m4hi_11bb_evBoxOk 6 ⟨448, 449, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_1 :
    m4hi_11bb_evBoxOk 6 ⟨449, 451, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_2 :
    m4hi_11bb_evBoxOk 6 ⟨451, 453, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_3 :
    m4hi_11bb_evBoxOk 6 ⟨453, 455, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_4 :
    m4hi_11bb_evBoxOk 6 ⟨455, 457, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_5 :
    m4hi_11bb_evBoxOk 6 ⟨457, 458, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_6 :
    m4hi_11bb_evBoxOk 6 ⟨458, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_7 :
    m4hi_11bb_evBoxOk 6 ⟨459, 460, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_8 :
    m4hi_11bb_evBoxOk 6 ⟨460, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_9 :
    m4hi_11bb_evBoxOk 6 ⟨461, 462, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_10 :
    m4hi_11bb_evBoxOk 6 ⟨462, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_11 :
    m4hi_11bb_evBoxOk 6 ⟨463, 464, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_12 :
    m4hi_11bb_evBoxOk 6 ⟨464, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_13 :
    m4hi_11bb_evBoxOk 6 ⟨465, 466, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_14 :
    m4hi_11bb_evBoxOk 6 ⟨466, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_15 :
    m4hi_11bb_evBoxOk 6 ⟨467, 468, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_16 :
    m4hi_11bb_evBoxOk 6 ⟨468, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_17 :
    m4hi_11bb_evBoxOk 6 ⟨469, 470, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_18 :
    m4hi_11bb_evBoxOk 6 ⟨470, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_19 :
    m4hi_11bb_evBoxOk 6 ⟨471, 473, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_20 :
    m4hi_11bb_evBoxOk 6 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_21 :
    m4hi_11bb_evBoxOk 6 ⟨475, 477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_22 :
    m4hi_11bb_evBoxOk 6 ⟨477, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_23 :
    m4hi_11bb_evBoxOk 6 ⟨479, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_24 :
    m4hi_11bb_evBoxOk 6 ⟨481, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_25 :
    m4hi_11bb_evBoxOk 6 ⟨483, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_26 :
    m4hi_11bb_evBoxOk 6 ⟨485, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_27 :
    m4hi_11bb_evBoxOk 6 ⟨487, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_28 :
    m4hi_11bb_evBoxOk 6 ⟨489, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_29 :
    m4hi_11bb_evBoxOk 6 ⟨491, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_30 :
    m4hi_11bb_evBoxOk 6 ⟨493, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_31 :
    m4hi_11bb_evBoxOk 6 ⟨495, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_32 :
    m4hi_11bb_evBoxOk 6 ⟨497, 501, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_33 :
    m4hi_11bb_evBoxOk 6 ⟨501, 505, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_34 :
    m4hi_11bb_evBoxOk 6 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_35 :
    m4hi_11bb_evBoxOk 6 ⟨509, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_36 :
    m4hi_11bb_evBoxOk 6 ⟨513, 517, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_37 :
    m4hi_11bb_evBoxOk 6 ⟨517, 521, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_38 :
    m4hi_11bb_evBoxOk 6 ⟨521, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_39 :
    m4hi_11bb_evBoxOk 6 ⟨525, 529, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_40 :
    m4hi_11bb_evBoxOk 6 ⟨529, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_41 :
    m4hi_11bb_evBoxOk 6 ⟨533, 537, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_42 :
    m4hi_11bb_evBoxOk 6 ⟨537, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_43 :
    m4hi_11bb_evBoxOk 6 ⟨541, 545, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_44 :
    m4hi_11bb_evBoxOk 6 ⟨545, 549, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_45 :
    m4hi_11bb_evBoxOk 6 ⟨549, 553, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_46 :
    m4hi_11bb_evBoxOk 6 ⟨553, 557, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_47 :
    m4hi_11bb_evBoxOk 6 ⟨557, 561, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_48 :
    m4hi_11bb_evBoxOk 6 ⟨561, 569, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_49 :
    m4hi_11bb_evBoxOk 6 ⟨569, 577, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_50 :
    m4hi_11bb_evBoxOk 6 ⟨577, 585, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_51 :
    m4hi_11bb_evBoxOk 6 ⟨585, 593, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_52 :
    m4hi_11bb_evBoxOk 6 ⟨593, 601, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_53 :
    m4hi_11bb_evBoxOk 6 ⟨601, 609, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_54 :
    m4hi_11bb_evBoxOk 6 ⟨609, 617, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_55 :
    m4hi_11bb_evBoxOk 6 ⟨617, 625, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_56 :
    m4hi_11bb_evBoxOk 6 ⟨625, 633, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_57 :
    m4hi_11bb_evBoxOk 6 ⟨633, 641, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_58 :
    m4hi_11bb_evBoxOk 6 ⟨641, 649, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_59 :
    m4hi_11bb_evBoxOk 6 ⟨649, 657, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_60 :
    m4hi_11bb_evBoxOk 6 ⟨657, 665, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_61 :
    m4hi_11bb_evBoxOk 6 ⟨665, 681, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_62 :
    m4hi_11bb_evBoxOk 6 ⟨681, 697, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_63 :
    m4hi_11bb_evBoxOk 6 ⟨697, 713, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_64 :
    m4hi_11bb_evBoxOk 6 ⟨713, 729, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_65 :
    m4hi_11bb_evBoxOk 6 ⟨729, 745, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_66 :
    m4hi_11bb_evBoxOk 6 ⟨745, 761, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_67 :
    m4hi_11bb_evBoxOk 6 ⟨761, 777, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_68 :
    m4hi_11bb_evBoxOk 6 ⟨777, 793, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_69 :
    m4hi_11bb_evBoxOk 6 ⟨793, 809, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_70 :
    m4hi_11bb_evBoxOk 6 ⟨809, 825, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_71 :
    m4hi_11bb_evBoxOk 6 ⟨825, 841, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_72 :
    m4hi_11bb_evBoxOk 6 ⟨841, 857, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_73 :
    m4hi_11bb_evBoxOk 6 ⟨857, 873, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_74 :
    m4hi_11bb_evBoxOk 6 ⟨873, 905, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_75 :
    m4hi_11bb_evBoxOk 6 ⟨905, 937, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_76 :
    m4hi_11bb_evBoxOk 6 ⟨937, 969, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_77 :
    m4hi_11bb_evBoxOk 6 ⟨969, 1001, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_78 :
    m4hi_11bb_evBoxOk 6 ⟨1001, 1033, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_79 :
    m4hi_11bb_evBoxOk 6 ⟨1033, 1065, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_80 :
    m4hi_11bb_evBoxOk 6 ⟨1065, 1097, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_81 :
    m4hi_11bb_evBoxOk 6 ⟨1097, 1129, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_82 :
    m4hi_11bb_evBoxOk 6 ⟨1129, 1161, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_83 :
    m4hi_11bb_evBoxOk 6 ⟨1161, 1193, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_84 :
    m4hi_11bb_evBoxOk 6 ⟨1193, 1225, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_85 :
    m4hi_11bb_evBoxOk 6 ⟨1225, 1257, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_86 :
    m4hi_11bb_evBoxOk 6 ⟨1257, 1289, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_87 :
    m4hi_11bb_evBoxOk 6 ⟨1289, 1321, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_88 :
    m4hi_11bb_evBoxOk 6 ⟨1321, 1353, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_89 :
    m4hi_11bb_evBoxOk 6 ⟨1353, 1417, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_90 :
    m4hi_11bb_evBoxOk 6 ⟨1417, 1481, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_91 :
    m4hi_11bb_evBoxOk 6 ⟨1481, 1545, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_92 :
    m4hi_11bb_evBoxOk 6 ⟨1545, 1609, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_93 :
    m4hi_11bb_evBoxOk 6 ⟨1609, 1673, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_94 :
    m4hi_11bb_evBoxOk 6 ⟨1673, 1737, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_95 :
    m4hi_11bb_evBoxOk 6 ⟨1737, 1801, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_96 :
    m4hi_11bb_evBoxOk 6 ⟨1801, 1865, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_97 :
    m4hi_11bb_evBoxOk 6 ⟨1865, 1929, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_98 :
    m4hi_11bb_evBoxOk 6 ⟨1929, 1993, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_99 :
    m4hi_11bb_evBoxOk 6 ⟨1993, 2057, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_100 :
    m4hi_11bb_evBoxOk 6 ⟨2057, 2121, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_101 :
    m4hi_11bb_evBoxOk 6 ⟨2121, 2185, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_102 :
    m4hi_11bb_evBoxOk 6 ⟨2185, 2249, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_103 :
    m4hi_11bb_evBoxOk 6 ⟨2249, 2313, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_104 :
    m4hi_11bb_evBoxOk 6 ⟨2313, 2377, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_105 :
    m4hi_11bb_evBoxOk 6 ⟨2377, 2505, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_106 :
    m4hi_11bb_evBoxOk 6 ⟨2505, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_11bb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      6 40 1
      657 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      6 40 1
      7 1 (m4hi_11bb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_59 <|
  hr
private theorem m4hi_11bb_ev6_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      6 40 1
      657 64 m4hi_11bb_ev6_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_11bb_ev6_106 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_11bb_ev6_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11bb_m11 m4hi_11bb_m12 m4hi_11bb_m22
      m4hi_11bb_m11Col m4hi_11bb_m12Col m4hi_11bb_m22Col
      m4hi_11bb_hsI m4hi_11bb_hσI m4hi_11bb_heI
      6 40 1
      7 1 m4hi_11bb_ev6_boxes = true :=
  m4hi_11bb_ev6_ok_s0 <|
  m4hi_11bb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
