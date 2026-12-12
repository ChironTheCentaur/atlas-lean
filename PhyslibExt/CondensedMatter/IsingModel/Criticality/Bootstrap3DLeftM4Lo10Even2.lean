/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo10Core

/-!
# Mixed Even Chunk 2 for `[0.506,0.507]x[1.225,1.2325]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4lo_10` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_10_ev4_0 :
    m4lo_10_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_1 :
    m4lo_10_evBoxOk 4 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_2 :
    m4lo_10_evBoxOk 4 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_3 :
    m4lo_10_evBoxOk 4 ⟨163, 164, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_4 :
    m4lo_10_evBoxOk 4 ⟨164, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_5 :
    m4lo_10_evBoxOk 4 ⟨165, 166, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_6 :
    m4lo_10_evBoxOk 4 ⟨166, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_7 :
    m4lo_10_evBoxOk 4 ⟨167, 169, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_8 :
    m4lo_10_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_9 :
    m4lo_10_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_10 :
    m4lo_10_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_11 :
    m4lo_10_evBoxOk 4 ⟨175, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_12 :
    m4lo_10_evBoxOk 4 ⟨177, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_13 :
    m4lo_10_evBoxOk 4 ⟨179, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_14 :
    m4lo_10_evBoxOk 4 ⟨181, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_15 :
    m4lo_10_evBoxOk 4 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_16 :
    m4lo_10_evBoxOk 4 ⟨185, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_17 :
    m4lo_10_evBoxOk 4 ⟨187, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_18 :
    m4lo_10_evBoxOk 4 ⟨189, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_19 :
    m4lo_10_evBoxOk 4 ⟨191, 193, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_20 :
    m4lo_10_evBoxOk 4 ⟨193, 195, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_21 :
    m4lo_10_evBoxOk 4 ⟨195, 197, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_22 :
    m4lo_10_evBoxOk 4 ⟨197, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_23 :
    m4lo_10_evBoxOk 4 ⟨199, 201, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_24 :
    m4lo_10_evBoxOk 4 ⟨201, 203, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_25 :
    m4lo_10_evBoxOk 4 ⟨203, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_26 :
    m4lo_10_evBoxOk 4 ⟨205, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_27 :
    m4lo_10_evBoxOk 4 ⟨207, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_28 :
    m4lo_10_evBoxOk 4 ⟨209, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_29 :
    m4lo_10_evBoxOk 4 ⟨211, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_30 :
    m4lo_10_evBoxOk 4 ⟨213, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_31 :
    m4lo_10_evBoxOk 4 ⟨215, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_32 :
    m4lo_10_evBoxOk 4 ⟨217, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_33 :
    m4lo_10_evBoxOk 4 ⟨219, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_34 :
    m4lo_10_evBoxOk 4 ⟨221, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_35 :
    m4lo_10_evBoxOk 4 ⟨223, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_36 :
    m4lo_10_evBoxOk 4 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_37 :
    m4lo_10_evBoxOk 4 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_38 :
    m4lo_10_evBoxOk 4 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_39 :
    m4lo_10_evBoxOk 4 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_40 :
    m4lo_10_evBoxOk 4 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_41 :
    m4lo_10_evBoxOk 4 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_42 :
    m4lo_10_evBoxOk 4 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_43 :
    m4lo_10_evBoxOk 4 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_44 :
    m4lo_10_evBoxOk 4 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_45 :
    m4lo_10_evBoxOk 4 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_46 :
    m4lo_10_evBoxOk 4 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_47 :
    m4lo_10_evBoxOk 4 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_48 :
    m4lo_10_evBoxOk 4 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_49 :
    m4lo_10_evBoxOk 4 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_50 :
    m4lo_10_evBoxOk 4 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_51 :
    m4lo_10_evBoxOk 4 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_52 :
    m4lo_10_evBoxOk 4 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_53 :
    m4lo_10_evBoxOk 4 ⟨259, 261, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_54 :
    m4lo_10_evBoxOk 4 ⟨261, 263, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_55 :
    m4lo_10_evBoxOk 4 ⟨263, 265, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_56 :
    m4lo_10_evBoxOk 4 ⟨265, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_57 :
    m4lo_10_evBoxOk 4 ⟨269, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_58 :
    m4lo_10_evBoxOk 4 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_59 :
    m4lo_10_evBoxOk 4 ⟨277, 281, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_60 :
    m4lo_10_evBoxOk 4 ⟨281, 285, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_61 :
    m4lo_10_evBoxOk 4 ⟨285, 289, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_62 :
    m4lo_10_evBoxOk 4 ⟨289, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_63 :
    m4lo_10_evBoxOk 4 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_64 :
    m4lo_10_evBoxOk 4 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_65 :
    m4lo_10_evBoxOk 4 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_66 :
    m4lo_10_evBoxOk 4 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_67 :
    m4lo_10_evBoxOk 4 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_68 :
    m4lo_10_evBoxOk 4 ⟨313, 321, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_69 :
    m4lo_10_evBoxOk 4 ⟨321, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_70 :
    m4lo_10_evBoxOk 4 ⟨329, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_71 :
    m4lo_10_evBoxOk 4 ⟨337, 345, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_72 :
    m4lo_10_evBoxOk 4 ⟨345, 353, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_73 :
    m4lo_10_evBoxOk 4 ⟨353, 361, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_74 :
    m4lo_10_evBoxOk 4 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_75 :
    m4lo_10_evBoxOk 4 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_76 :
    m4lo_10_evBoxOk 4 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_77 :
    m4lo_10_evBoxOk 4 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_78 :
    m4lo_10_evBoxOk 4 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_79 :
    m4lo_10_evBoxOk 4 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_80 :
    m4lo_10_evBoxOk 4 ⟨409, 417, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_81 :
    m4lo_10_evBoxOk 4 ⟨417, 425, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_82 :
    m4lo_10_evBoxOk 4 ⟨425, 441, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_83 :
    m4lo_10_evBoxOk 4 ⟨441, 457, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_84 :
    m4lo_10_evBoxOk 4 ⟨457, 473, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_85 :
    m4lo_10_evBoxOk 4 ⟨473, 489, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_86 :
    m4lo_10_evBoxOk 4 ⟨489, 505, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_87 :
    m4lo_10_evBoxOk 4 ⟨505, 521, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_88 :
    m4lo_10_evBoxOk 4 ⟨521, 537, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_89 :
    m4lo_10_evBoxOk 4 ⟨537, 553, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_90 :
    m4lo_10_evBoxOk 4 ⟨553, 569, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_91 :
    m4lo_10_evBoxOk 4 ⟨569, 585, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_92 :
    m4lo_10_evBoxOk 4 ⟨585, 601, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_93 :
    m4lo_10_evBoxOk 4 ⟨601, 617, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_94 :
    m4lo_10_evBoxOk 4 ⟨617, 633, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_95 :
    m4lo_10_evBoxOk 4 ⟨633, 649, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_96 :
    m4lo_10_evBoxOk 4 ⟨649, 665, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_97 :
    m4lo_10_evBoxOk 4 ⟨665, 697, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_98 :
    m4lo_10_evBoxOk 4 ⟨697, 729, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_99 :
    m4lo_10_evBoxOk 4 ⟨729, 761, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_100 :
    m4lo_10_evBoxOk 4 ⟨761, 793, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_101 :
    m4lo_10_evBoxOk 4 ⟨793, 825, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_102 :
    m4lo_10_evBoxOk 4 ⟨825, 857, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_103 :
    m4lo_10_evBoxOk 4 ⟨857, 889, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_104 :
    m4lo_10_evBoxOk 4 ⟨889, 921, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_105 :
    m4lo_10_evBoxOk 4 ⟨921, 953, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_106 :
    m4lo_10_evBoxOk 4 ⟨953, 985, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_107 :
    m4lo_10_evBoxOk 4 ⟨985, 1017, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_108 :
    m4lo_10_evBoxOk 4 ⟨1017, 1049, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_109 :
    m4lo_10_evBoxOk 4 ⟨1049, 1081, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_110 :
    m4lo_10_evBoxOk 4 ⟨1081, 1113, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_111 :
    m4lo_10_evBoxOk 4 ⟨1113, 1145, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_112 :
    m4lo_10_evBoxOk 4 ⟨1145, 1177, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_113 :
    m4lo_10_evBoxOk 4 ⟨1177, 1209, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_114 :
    m4lo_10_evBoxOk 4 ⟨1209, 1273, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_115 :
    m4lo_10_evBoxOk 4 ⟨1273, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4lo_10_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_10_m11 m4lo_10_m12 m4lo_10_m22
      m4lo_10_m11Col m4lo_10_m12Col m4lo_10_m22Col
      m4lo_10_hsI m4lo_10_hσI m4lo_10_heI
      4 40 1
      281 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_10_m11 m4lo_10_m12 m4lo_10_m22
      m4lo_10_m11Col m4lo_10_m12Col m4lo_10_m22Col
      m4lo_10_hsI m4lo_10_hσI m4lo_10_heI
      4 40 1
      5 1 (m4lo_10_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_59 <|
  hr
private theorem m4lo_10_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_10_m11 m4lo_10_m12 m4lo_10_m22
      m4lo_10_m11Col m4lo_10_m12Col m4lo_10_m22Col
      m4lo_10_hsI m4lo_10_hσI m4lo_10_heI
      4 40 1
      281 32 m4lo_10_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4lo_10_ev4_115 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4lo_10_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_10_m11 m4lo_10_m12 m4lo_10_m22
      m4lo_10_m11Col m4lo_10_m12Col m4lo_10_m22Col
      m4lo_10_hsI m4lo_10_hσI m4lo_10_heI
      4 40 1
      5 1 m4lo_10_ev4_boxes = true :=
  m4lo_10_ev4_ok_s0 <|
  m4lo_10_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
