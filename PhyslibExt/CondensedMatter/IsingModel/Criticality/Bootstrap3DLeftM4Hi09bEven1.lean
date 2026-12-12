/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi09bCore

/-!
# Mixed Even Chunk 1 for `[0.508,0.5085]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4hi_09b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_09b_ev2_0 :
    m4hi_09b_evBoxOk 2 ⟨384, 385, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_1 :
    m4hi_09b_evBoxOk 2 ⟨385, 387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_2 :
    m4hi_09b_evBoxOk 2 ⟨387, 391, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_3 :
    m4hi_09b_evBoxOk 2 ⟨391, 395, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_4 :
    m4hi_09b_evBoxOk 2 ⟨395, 399, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_5 :
    m4hi_09b_evBoxOk 2 ⟨399, 403, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_6 :
    m4hi_09b_evBoxOk 2 ⟨403, 407, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_7 :
    m4hi_09b_evBoxOk 2 ⟨407, 411, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_8 :
    m4hi_09b_evBoxOk 2 ⟨411, 415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_9 :
    m4hi_09b_evBoxOk 2 ⟨415, 419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_10 :
    m4hi_09b_evBoxOk 2 ⟨419, 423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_11 :
    m4hi_09b_evBoxOk 2 ⟨423, 427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_12 :
    m4hi_09b_evBoxOk 2 ⟨427, 435, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_13 :
    m4hi_09b_evBoxOk 2 ⟨435, 443, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_14 :
    m4hi_09b_evBoxOk 2 ⟨443, 451, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_15 :
    m4hi_09b_evBoxOk 2 ⟨451, 459, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_16 :
    m4hi_09b_evBoxOk 2 ⟨459, 467, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_17 :
    m4hi_09b_evBoxOk 2 ⟨467, 475, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_18 :
    m4hi_09b_evBoxOk 2 ⟨475, 483, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_19 :
    m4hi_09b_evBoxOk 2 ⟨483, 491, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_20 :
    m4hi_09b_evBoxOk 2 ⟨491, 495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_21 :
    m4hi_09b_evBoxOk 2 ⟨495, 499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_22 :
    m4hi_09b_evBoxOk 2 ⟨499, 503, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_23 :
    m4hi_09b_evBoxOk 2 ⟨503, 507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_24 :
    m4hi_09b_evBoxOk 2 ⟨507, 511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_25 :
    m4hi_09b_evBoxOk 2 ⟨511, 515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_26 :
    m4hi_09b_evBoxOk 2 ⟨515, 519, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_27 :
    m4hi_09b_evBoxOk 2 ⟨519, 523, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_28 :
    m4hi_09b_evBoxOk 2 ⟨523, 527, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_29 :
    m4hi_09b_evBoxOk 2 ⟨527, 531, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_30 :
    m4hi_09b_evBoxOk 2 ⟨531, 535, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_31 :
    m4hi_09b_evBoxOk 2 ⟨535, 539, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_32 :
    m4hi_09b_evBoxOk 2 ⟨539, 543, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_33 :
    m4hi_09b_evBoxOk 2 ⟨543, 545, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_34 :
    m4hi_09b_evBoxOk 2 ⟨545, 547, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_35 :
    m4hi_09b_evBoxOk 2 ⟨547, 549, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_36 :
    m4hi_09b_evBoxOk 2 ⟨549, 551, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_37 :
    m4hi_09b_evBoxOk 2 ⟨551, 553, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_38 :
    m4hi_09b_evBoxOk 2 ⟨553, 555, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_39 :
    m4hi_09b_evBoxOk 2 ⟨555, 557, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_40 :
    m4hi_09b_evBoxOk 2 ⟨557, 559, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_41 :
    m4hi_09b_evBoxOk 2 ⟨559, 561, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_42 :
    m4hi_09b_evBoxOk 2 ⟨561, 563, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_43 :
    m4hi_09b_evBoxOk 2 ⟨563, 565, 128, 18, 8, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_44 :
    m4hi_09b_evBoxOk 2 ⟨565, 567, 128, 18, 8, 2⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_45 :
    m4hi_09b_evBoxOk 2 ⟨567, 568, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_46 :
    m4hi_09b_evBoxOk 2 ⟨284, 285, 64, 18, 8, 2⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_47 :
    m4hi_09b_evBoxOk 2 ⟨285, 286, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_48 :
    m4hi_09b_evBoxOk 2 ⟨286, 287, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_49 :
    m4hi_09b_evBoxOk 2 ⟨287, 288, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_50 :
    m4hi_09b_evBoxOk 2 ⟨288, 289, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_51 :
    m4hi_09b_evBoxOk 2 ⟨289, 290, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_52 :
    m4hi_09b_evBoxOk 2 ⟨290, 291, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_53 :
    m4hi_09b_evBoxOk 2 ⟨291, 292, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_54 :
    m4hi_09b_evBoxOk 2 ⟨292, 293, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_55 :
    m4hi_09b_evBoxOk 2 ⟨293, 294, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_56 :
    m4hi_09b_evBoxOk 2 ⟨294, 295, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_57 :
    m4hi_09b_evBoxOk 2 ⟨295, 296, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_58 :
    m4hi_09b_evBoxOk 2 ⟨148, 149, 32, 18, 8, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_59 :
    m4hi_09b_evBoxOk 2 ⟨149, 150, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_60 :
    m4hi_09b_evBoxOk 2 ⟨150, 151, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_61 :
    m4hi_09b_evBoxOk 2 ⟨151, 152, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_62 :
    m4hi_09b_evBoxOk 2 ⟨152, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_63 :
    m4hi_09b_evBoxOk 2 ⟨153, 154, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_64 :
    m4hi_09b_evBoxOk 2 ⟨154, 155, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_65 :
    m4hi_09b_evBoxOk 2 ⟨155, 156, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_66 :
    m4hi_09b_evBoxOk 2 ⟨156, 157, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_67 :
    m4hi_09b_evBoxOk 2 ⟨157, 158, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_68 :
    m4hi_09b_evBoxOk 2 ⟨158, 159, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_69 :
    m4hi_09b_evBoxOk 2 ⟨159, 160, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_70 :
    m4hi_09b_evBoxOk 2 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_71 :
    m4hi_09b_evBoxOk 2 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_72 :
    m4hi_09b_evBoxOk 2 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_73 :
    m4hi_09b_evBoxOk 2 ⟨163, 164, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_74 :
    m4hi_09b_evBoxOk 2 ⟨164, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_75 :
    m4hi_09b_evBoxOk 2 ⟨165, 166, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_76 :
    m4hi_09b_evBoxOk 2 ⟨166, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_77 :
    m4hi_09b_evBoxOk 2 ⟨167, 169, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_78 :
    m4hi_09b_evBoxOk 2 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_79 :
    m4hi_09b_evBoxOk 2 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_80 :
    m4hi_09b_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_81 :
    m4hi_09b_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_82 :
    m4hi_09b_evBoxOk 2 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_83 :
    m4hi_09b_evBoxOk 2 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_84 :
    m4hi_09b_evBoxOk 2 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_85 :
    m4hi_09b_evBoxOk 2 ⟨183, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_86 :
    m4hi_09b_evBoxOk 2 ⟨185, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_87 :
    m4hi_09b_evBoxOk 2 ⟨187, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_88 :
    m4hi_09b_evBoxOk 2 ⟨189, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_89 :
    m4hi_09b_evBoxOk 2 ⟨191, 193, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_90 :
    m4hi_09b_evBoxOk 2 ⟨193, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_91 :
    m4hi_09b_evBoxOk 2 ⟨195, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_92 :
    m4hi_09b_evBoxOk 2 ⟨197, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_93 :
    m4hi_09b_evBoxOk 2 ⟨199, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_94 :
    m4hi_09b_evBoxOk 2 ⟨201, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_95 :
    m4hi_09b_evBoxOk 2 ⟨203, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_96 :
    m4hi_09b_evBoxOk 2 ⟨205, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_97 :
    m4hi_09b_evBoxOk 2 ⟨207, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_98 :
    m4hi_09b_evBoxOk 2 ⟨209, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_99 :
    m4hi_09b_evBoxOk 2 ⟨211, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_100 :
    m4hi_09b_evBoxOk 2 ⟨213, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_101 :
    m4hi_09b_evBoxOk 2 ⟨215, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_102 :
    m4hi_09b_evBoxOk 2 ⟨217, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_103 :
    m4hi_09b_evBoxOk 2 ⟨219, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_104 :
    m4hi_09b_evBoxOk 2 ⟨221, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_105 :
    m4hi_09b_evBoxOk 2 ⟨223, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_106 :
    m4hi_09b_evBoxOk 2 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_107 :
    m4hi_09b_evBoxOk 2 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_108 :
    m4hi_09b_evBoxOk 2 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_109 :
    m4hi_09b_evBoxOk 2 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_110 :
    m4hi_09b_evBoxOk 2 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_111 :
    m4hi_09b_evBoxOk 2 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_112 :
    m4hi_09b_evBoxOk 2 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_113 :
    m4hi_09b_evBoxOk 2 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_114 :
    m4hi_09b_evBoxOk 2 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_115 :
    m4hi_09b_evBoxOk 2 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_116 :
    m4hi_09b_evBoxOk 2 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_117 :
    m4hi_09b_evBoxOk 2 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_118 :
    m4hi_09b_evBoxOk 2 ⟨249, 251, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_119 :
    m4hi_09b_evBoxOk 2 ⟨251, 255, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_120 :
    m4hi_09b_evBoxOk 2 ⟨255, 259, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_121 :
    m4hi_09b_evBoxOk 2 ⟨259, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_122 :
    m4hi_09b_evBoxOk 2 ⟨263, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_123 :
    m4hi_09b_evBoxOk 2 ⟨267, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_124 :
    m4hi_09b_evBoxOk 2 ⟨271, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_125 :
    m4hi_09b_evBoxOk 2 ⟨275, 279, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_126 :
    m4hi_09b_evBoxOk 2 ⟨279, 283, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_127 :
    m4hi_09b_evBoxOk 2 ⟨283, 287, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_128 :
    m4hi_09b_evBoxOk 2 ⟨287, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_129 :
    m4hi_09b_evBoxOk 2 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_130 :
    m4hi_09b_evBoxOk 2 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_131 :
    m4hi_09b_evBoxOk 2 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_132 :
    m4hi_09b_evBoxOk 2 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_133 :
    m4hi_09b_evBoxOk 2 ⟨307, 315, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_134 :
    m4hi_09b_evBoxOk 2 ⟨315, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_135 :
    m4hi_09b_evBoxOk 2 ⟨323, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_136 :
    m4hi_09b_evBoxOk 2 ⟨331, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_137 :
    m4hi_09b_evBoxOk 2 ⟨339, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_138 :
    m4hi_09b_evBoxOk 2 ⟨347, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_139 :
    m4hi_09b_evBoxOk 2 ⟨355, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_140 :
    m4hi_09b_evBoxOk 2 ⟨363, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_141 :
    m4hi_09b_evBoxOk 2 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_142 :
    m4hi_09b_evBoxOk 2 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_143 :
    m4hi_09b_evBoxOk 2 ⟨387, 395, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_144 :
    m4hi_09b_evBoxOk 2 ⟨395, 403, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_145 :
    m4hi_09b_evBoxOk 2 ⟨403, 411, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_146 :
    m4hi_09b_evBoxOk 2 ⟨411, 419, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_147 :
    m4hi_09b_evBoxOk 2 ⟨419, 435, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_148 :
    m4hi_09b_evBoxOk 2 ⟨435, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_149 :
    m4hi_09b_evBoxOk 2 ⟨451, 467, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_150 :
    m4hi_09b_evBoxOk 2 ⟨467, 483, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_151 :
    m4hi_09b_evBoxOk 2 ⟨483, 499, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_152 :
    m4hi_09b_evBoxOk 2 ⟨499, 515, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_153 :
    m4hi_09b_evBoxOk 2 ⟨515, 531, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_154 :
    m4hi_09b_evBoxOk 2 ⟨531, 547, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_155 :
    m4hi_09b_evBoxOk 2 ⟨547, 563, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_156 :
    m4hi_09b_evBoxOk 2 ⟨563, 579, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_157 :
    m4hi_09b_evBoxOk 2 ⟨579, 595, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_158 :
    m4hi_09b_evBoxOk 2 ⟨595, 611, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_159 :
    m4hi_09b_evBoxOk 2 ⟨611, 627, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_160 :
    m4hi_09b_evBoxOk 2 ⟨627, 643, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_161 :
    m4hi_09b_evBoxOk 2 ⟨643, 659, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_162 :
    m4hi_09b_evBoxOk 2 ⟨659, 675, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_163 :
    m4hi_09b_evBoxOk 2 ⟨675, 707, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_164 :
    m4hi_09b_evBoxOk 2 ⟨707, 739, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_165 :
    m4hi_09b_evBoxOk 2 ⟨739, 771, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_166 :
    m4hi_09b_evBoxOk 2 ⟨771, 803, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_167 :
    m4hi_09b_evBoxOk 2 ⟨803, 835, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_168 :
    m4hi_09b_evBoxOk 2 ⟨835, 867, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_169 :
    m4hi_09b_evBoxOk 2 ⟨867, 899, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_170 :
    m4hi_09b_evBoxOk 2 ⟨899, 931, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_171 :
    m4hi_09b_evBoxOk 2 ⟨931, 963, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_172 :
    m4hi_09b_evBoxOk 2 ⟨963, 995, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_173 :
    m4hi_09b_evBoxOk 2 ⟨995, 1027, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_174 :
    m4hi_09b_evBoxOk 2 ⟨1027, 1059, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_175 :
    m4hi_09b_evBoxOk 2 ⟨1059, 1091, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_176 :
    m4hi_09b_evBoxOk 2 ⟨1091, 1123, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_177 :
    m4hi_09b_evBoxOk 2 ⟨1123, 1155, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_178 :
    m4hi_09b_evBoxOk 2 ⟨1155, 1187, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_179 :
    m4hi_09b_evBoxOk 2 ⟨1187, 1219, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_180 :
    m4hi_09b_evBoxOk 2 ⟨1219, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      150 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      3 1 (m4hi_09b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_59 <|
  hr
private theorem m4hi_09b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      255 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      150 32 (m4hi_09b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_119 <|
  hr
private theorem m4hi_09b_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      1219 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      255 32 (m4hi_09b_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_179 <|
  hr
private theorem m4hi_09b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      1219 32 m4hi_09b_ev2_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev2_180 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_09b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      2 40 1
      3 1 m4hi_09b_ev2_boxes = true :=
  m4hi_09b_ev2_ok_s0 <|
  m4hi_09b_ev2_ok_s1 <|
  m4hi_09b_ev2_ok_s2 <|
  m4hi_09b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
