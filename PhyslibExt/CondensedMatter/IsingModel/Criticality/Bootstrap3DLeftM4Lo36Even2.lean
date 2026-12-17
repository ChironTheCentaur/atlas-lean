/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo36Core

/-!
# Mixed Even Chunk 2 for `[0.508,0.509]x[1.21,1.2175]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_36` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_36_ev4_0 :
    m4lo_36_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_1 :
    m4lo_36_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_2 :
    m4lo_36_evBoxOk 4 ⟨323, 325, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_3 :
    m4lo_36_evBoxOk 4 ⟨325, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_4 :
    m4lo_36_evBoxOk 4 ⟨327, 329, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_5 :
    m4lo_36_evBoxOk 4 ⟨329, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_6 :
    m4lo_36_evBoxOk 4 ⟨331, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_7 :
    m4lo_36_evBoxOk 4 ⟨333, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_8 :
    m4lo_36_evBoxOk 4 ⟨335, 337, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_9 :
    m4lo_36_evBoxOk 4 ⟨337, 339, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_10 :
    m4lo_36_evBoxOk 4 ⟨339, 341, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_11 :
    m4lo_36_evBoxOk 4 ⟨341, 345, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_12 :
    m4lo_36_evBoxOk 4 ⟨345, 349, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_13 :
    m4lo_36_evBoxOk 4 ⟨349, 353, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_14 :
    m4lo_36_evBoxOk 4 ⟨353, 357, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_15 :
    m4lo_36_evBoxOk 4 ⟨357, 361, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_16 :
    m4lo_36_evBoxOk 4 ⟨361, 365, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_17 :
    m4lo_36_evBoxOk 4 ⟨365, 369, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_18 :
    m4lo_36_evBoxOk 4 ⟨369, 373, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_19 :
    m4lo_36_evBoxOk 4 ⟨373, 377, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_20 :
    m4lo_36_evBoxOk 4 ⟨377, 381, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_21 :
    m4lo_36_evBoxOk 4 ⟨381, 385, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_22 :
    m4lo_36_evBoxOk 4 ⟨385, 389, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_23 :
    m4lo_36_evBoxOk 4 ⟨389, 393, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_24 :
    m4lo_36_evBoxOk 4 ⟨393, 397, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_25 :
    m4lo_36_evBoxOk 4 ⟨397, 401, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_26 :
    m4lo_36_evBoxOk 4 ⟨401, 405, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_27 :
    m4lo_36_evBoxOk 4 ⟨405, 409, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_28 :
    m4lo_36_evBoxOk 4 ⟨409, 413, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_29 :
    m4lo_36_evBoxOk 4 ⟨413, 417, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_30 :
    m4lo_36_evBoxOk 4 ⟨417, 421, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_31 :
    m4lo_36_evBoxOk 4 ⟨421, 425, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_32 :
    m4lo_36_evBoxOk 4 ⟨425, 429, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_33 :
    m4lo_36_evBoxOk 4 ⟨429, 433, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_34 :
    m4lo_36_evBoxOk 4 ⟨433, 437, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_35 :
    m4lo_36_evBoxOk 4 ⟨437, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_36 :
    m4lo_36_evBoxOk 4 ⟨441, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_37 :
    m4lo_36_evBoxOk 4 ⟨445, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_38 :
    m4lo_36_evBoxOk 4 ⟨449, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_39 :
    m4lo_36_evBoxOk 4 ⟨453, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_40 :
    m4lo_36_evBoxOk 4 ⟨457, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_41 :
    m4lo_36_evBoxOk 4 ⟨461, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_42 :
    m4lo_36_evBoxOk 4 ⟨465, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_43 :
    m4lo_36_evBoxOk 4 ⟨469, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_44 :
    m4lo_36_evBoxOk 4 ⟨473, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_45 :
    m4lo_36_evBoxOk 4 ⟨477, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_46 :
    m4lo_36_evBoxOk 4 ⟨481, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_47 :
    m4lo_36_evBoxOk 4 ⟨485, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_48 :
    m4lo_36_evBoxOk 4 ⟨489, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_49 :
    m4lo_36_evBoxOk 4 ⟨493, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_50 :
    m4lo_36_evBoxOk 4 ⟨497, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_51 :
    m4lo_36_evBoxOk 4 ⟨501, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_52 :
    m4lo_36_evBoxOk 4 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_53 :
    m4lo_36_evBoxOk 4 ⟨509, 513, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_54 :
    m4lo_36_evBoxOk 4 ⟨513, 517, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_55 :
    m4lo_36_evBoxOk 4 ⟨517, 521, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_56 :
    m4lo_36_evBoxOk 4 ⟨521, 529, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_57 :
    m4lo_36_evBoxOk 4 ⟨529, 537, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_58 :
    m4lo_36_evBoxOk 4 ⟨537, 545, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_59 :
    m4lo_36_evBoxOk 4 ⟨545, 553, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_60 :
    m4lo_36_evBoxOk 4 ⟨553, 561, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_61 :
    m4lo_36_evBoxOk 4 ⟨561, 569, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_62 :
    m4lo_36_evBoxOk 4 ⟨569, 577, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_63 :
    m4lo_36_evBoxOk 4 ⟨577, 585, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_64 :
    m4lo_36_evBoxOk 4 ⟨585, 593, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_65 :
    m4lo_36_evBoxOk 4 ⟨593, 601, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_66 :
    m4lo_36_evBoxOk 4 ⟨601, 609, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_67 :
    m4lo_36_evBoxOk 4 ⟨609, 617, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_68 :
    m4lo_36_evBoxOk 4 ⟨617, 625, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_69 :
    m4lo_36_evBoxOk 4 ⟨625, 641, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_70 :
    m4lo_36_evBoxOk 4 ⟨641, 657, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_71 :
    m4lo_36_evBoxOk 4 ⟨657, 673, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_72 :
    m4lo_36_evBoxOk 4 ⟨673, 689, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_73 :
    m4lo_36_evBoxOk 4 ⟨689, 705, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_74 :
    m4lo_36_evBoxOk 4 ⟨705, 721, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_75 :
    m4lo_36_evBoxOk 4 ⟨721, 737, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_76 :
    m4lo_36_evBoxOk 4 ⟨737, 753, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_77 :
    m4lo_36_evBoxOk 4 ⟨753, 769, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_78 :
    m4lo_36_evBoxOk 4 ⟨769, 785, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_79 :
    m4lo_36_evBoxOk 4 ⟨785, 801, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_80 :
    m4lo_36_evBoxOk 4 ⟨801, 817, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_81 :
    m4lo_36_evBoxOk 4 ⟨817, 833, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_82 :
    m4lo_36_evBoxOk 4 ⟨833, 849, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_83 :
    m4lo_36_evBoxOk 4 ⟨849, 881, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_84 :
    m4lo_36_evBoxOk 4 ⟨881, 913, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_85 :
    m4lo_36_evBoxOk 4 ⟨913, 945, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_86 :
    m4lo_36_evBoxOk 4 ⟨945, 977, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_87 :
    m4lo_36_evBoxOk 4 ⟨977, 1009, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_88 :
    m4lo_36_evBoxOk 4 ⟨1009, 1041, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_89 :
    m4lo_36_evBoxOk 4 ⟨1041, 1073, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_90 :
    m4lo_36_evBoxOk 4 ⟨1073, 1105, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_91 :
    m4lo_36_evBoxOk 4 ⟨1105, 1137, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_92 :
    m4lo_36_evBoxOk 4 ⟨1137, 1169, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_93 :
    m4lo_36_evBoxOk 4 ⟨1169, 1201, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_94 :
    m4lo_36_evBoxOk 4 ⟨1201, 1233, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_95 :
    m4lo_36_evBoxOk 4 ⟨1233, 1265, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_96 :
    m4lo_36_evBoxOk 4 ⟨1265, 1297, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_97 :
    m4lo_36_evBoxOk 4 ⟨1297, 1329, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_98 :
    m4lo_36_evBoxOk 4 ⟨1329, 1393, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_99 :
    m4lo_36_evBoxOk 4 ⟨1393, 1457, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_100 :
    m4lo_36_evBoxOk 4 ⟨1457, 1521, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_101 :
    m4lo_36_evBoxOk 4 ⟨1521, 1585, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_102 :
    m4lo_36_evBoxOk 4 ⟨1585, 1649, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_103 :
    m4lo_36_evBoxOk 4 ⟨1649, 1713, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_104 :
    m4lo_36_evBoxOk 4 ⟨1713, 1777, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_105 :
    m4lo_36_evBoxOk 4 ⟨1777, 1841, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_106 :
    m4lo_36_evBoxOk 4 ⟨1841, 1905, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_107 :
    m4lo_36_evBoxOk 4 ⟨1905, 1969, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_108 :
    m4lo_36_evBoxOk 4 ⟨1969, 2033, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_109 :
    m4lo_36_evBoxOk 4 ⟨2033, 2097, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_110 :
    m4lo_36_evBoxOk 4 ⟨2097, 2161, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_111 :
    m4lo_36_evBoxOk 4 ⟨2161, 2225, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_112 :
    m4lo_36_evBoxOk 4 ⟨2225, 2289, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_113 :
    m4lo_36_evBoxOk 4 ⟨2289, 2353, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_114 :
    m4lo_36_evBoxOk 4 ⟨2353, 2417, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_115 :
    m4lo_36_evBoxOk 4 ⟨2417, 2545, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_116 :
    m4lo_36_evBoxOk 4 ⟨2545, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_36_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_36_m11 m4lo_36_m12 m4lo_36_m22
      m4lo_36_m11Col m4lo_36_m12Col m4lo_36_m22Col
      m4lo_36_hsI m4lo_36_hσI m4lo_36_heI
      4 40 1
      553 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_36_m11 m4lo_36_m12 m4lo_36_m22
      m4lo_36_m11Col m4lo_36_m12Col m4lo_36_m22Col
      m4lo_36_hsI m4lo_36_hσI m4lo_36_heI
      4 40 1
      5 1 (m4lo_36_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_59 <|
  hr
private theorem m4lo_36_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_36_m11 m4lo_36_m12 m4lo_36_m22
      m4lo_36_m11Col m4lo_36_m12Col m4lo_36_m22Col
      m4lo_36_hsI m4lo_36_hσI m4lo_36_heI
      4 40 1
      553 64 m4lo_36_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_36_ev4_116 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_36_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_36_m11 m4lo_36_m12 m4lo_36_m22
      m4lo_36_m11Col m4lo_36_m12Col m4lo_36_m22Col
      m4lo_36_hsI m4lo_36_hσI m4lo_36_heI
      4 40 1
      5 1 m4lo_36_ev4_boxes = true :=
  m4lo_36_ev4_ok_s0 <|
  m4lo_36_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
