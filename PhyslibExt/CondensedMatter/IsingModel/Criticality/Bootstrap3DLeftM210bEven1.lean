/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_ev2_0 :
    lm210b_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_1 :
    lm210b_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_2 :
    lm210b_evBoxOk 2 ⟨99, 101, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_3 :
    lm210b_evBoxOk 2 ⟨101, 103, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_4 :
    lm210b_evBoxOk 2 ⟨103, 105, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_5 :
    lm210b_evBoxOk 2 ⟨105, 107, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_6 :
    lm210b_evBoxOk 2 ⟨107, 109, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_7 :
    lm210b_evBoxOk 2 ⟨109, 111, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_8 :
    lm210b_evBoxOk 2 ⟨111, 113, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_9 :
    lm210b_evBoxOk 2 ⟨113, 115, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_10 :
    lm210b_evBoxOk 2 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_11 :
    lm210b_evBoxOk 2 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_12 :
    lm210b_evBoxOk 2 ⟨119, 121, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_13 :
    lm210b_evBoxOk 2 ⟨121, 123, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_14 :
    lm210b_evBoxOk 2 ⟨123, 125, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_15 :
    lm210b_evBoxOk 2 ⟨125, 127, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_16 :
    lm210b_evBoxOk 2 ⟨127, 129, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_17 :
    lm210b_evBoxOk 2 ⟨129, 131, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_18 :
    lm210b_evBoxOk 2 ⟨131, 133, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_19 :
    lm210b_evBoxOk 2 ⟨133, 135, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_20 :
    lm210b_evBoxOk 2 ⟨135, 137, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_21 :
    lm210b_evBoxOk 2 ⟨137, 139, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_22 :
    lm210b_evBoxOk 2 ⟨139, 141, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_23 :
    lm210b_evBoxOk 2 ⟨141, 143, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_24 :
    lm210b_evBoxOk 2 ⟨143, 145, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_25 :
    lm210b_evBoxOk 2 ⟨145, 147, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_26 :
    lm210b_evBoxOk 2 ⟨147, 149, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_27 :
    lm210b_evBoxOk 2 ⟨149, 151, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_28 :
    lm210b_evBoxOk 2 ⟨151, 153, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_29 :
    lm210b_evBoxOk 2 ⟨153, 155, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_30 :
    lm210b_evBoxOk 2 ⟨155, 157, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_31 :
    lm210b_evBoxOk 2 ⟨157, 159, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_32 :
    lm210b_evBoxOk 2 ⟨159, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_33 :
    lm210b_evBoxOk 2 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_34 :
    lm210b_evBoxOk 2 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_35 :
    lm210b_evBoxOk 2 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_36 :
    lm210b_evBoxOk 2 ⟨167, 169, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_37 :
    lm210b_evBoxOk 2 ⟨169, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_38 :
    lm210b_evBoxOk 2 ⟨171, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_39 :
    lm210b_evBoxOk 2 ⟨173, 175, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_40 :
    lm210b_evBoxOk 2 ⟨175, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_41 :
    lm210b_evBoxOk 2 ⟨177, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_42 :
    lm210b_evBoxOk 2 ⟨179, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_43 :
    lm210b_evBoxOk 2 ⟨181, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_44 :
    lm210b_evBoxOk 2 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_45 :
    lm210b_evBoxOk 2 ⟨185, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_46 :
    lm210b_evBoxOk 2 ⟨187, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_47 :
    lm210b_evBoxOk 2 ⟨189, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_48 :
    lm210b_evBoxOk 2 ⟨191, 193, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_49 :
    lm210b_evBoxOk 2 ⟨193, 195, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_50 :
    lm210b_evBoxOk 2 ⟨195, 197, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_51 :
    lm210b_evBoxOk 2 ⟨197, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_52 :
    lm210b_evBoxOk 2 ⟨199, 201, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_53 :
    lm210b_evBoxOk 2 ⟨201, 203, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_54 :
    lm210b_evBoxOk 2 ⟨203, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_55 :
    lm210b_evBoxOk 2 ⟨205, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_56 :
    lm210b_evBoxOk 2 ⟨207, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_57 :
    lm210b_evBoxOk 2 ⟨209, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_58 :
    lm210b_evBoxOk 2 ⟨211, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_59 :
    lm210b_evBoxOk 2 ⟨213, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_60 :
    lm210b_evBoxOk 2 ⟨215, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_61 :
    lm210b_evBoxOk 2 ⟨217, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_62 :
    lm210b_evBoxOk 2 ⟨219, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_63 :
    lm210b_evBoxOk 2 ⟨221, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_64 :
    lm210b_evBoxOk 2 ⟨223, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_65 :
    lm210b_evBoxOk 2 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_66 :
    lm210b_evBoxOk 2 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_67 :
    lm210b_evBoxOk 2 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_68 :
    lm210b_evBoxOk 2 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_69 :
    lm210b_evBoxOk 2 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_70 :
    lm210b_evBoxOk 2 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_71 :
    lm210b_evBoxOk 2 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_72 :
    lm210b_evBoxOk 2 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_73 :
    lm210b_evBoxOk 2 ⟨241, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_74 :
    lm210b_evBoxOk 2 ⟨243, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_75 :
    lm210b_evBoxOk 2 ⟨245, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_76 :
    lm210b_evBoxOk 2 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_77 :
    lm210b_evBoxOk 2 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_78 :
    lm210b_evBoxOk 2 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_79 :
    lm210b_evBoxOk 2 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_80 :
    lm210b_evBoxOk 2 ⟨255, 259, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_81 :
    lm210b_evBoxOk 2 ⟨259, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_82 :
    lm210b_evBoxOk 2 ⟨263, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_83 :
    lm210b_evBoxOk 2 ⟨267, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_84 :
    lm210b_evBoxOk 2 ⟨271, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_85 :
    lm210b_evBoxOk 2 ⟨275, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_86 :
    lm210b_evBoxOk 2 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_87 :
    lm210b_evBoxOk 2 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_88 :
    lm210b_evBoxOk 2 ⟨287, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_89 :
    lm210b_evBoxOk 2 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_90 :
    lm210b_evBoxOk 2 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_91 :
    lm210b_evBoxOk 2 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_92 :
    lm210b_evBoxOk 2 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_93 :
    lm210b_evBoxOk 2 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_94 :
    lm210b_evBoxOk 2 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_95 :
    lm210b_evBoxOk 2 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_96 :
    lm210b_evBoxOk 2 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_97 :
    lm210b_evBoxOk 2 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_98 :
    lm210b_evBoxOk 2 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_99 :
    lm210b_evBoxOk 2 ⟨331, 339, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_100 :
    lm210b_evBoxOk 2 ⟨339, 347, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_101 :
    lm210b_evBoxOk 2 ⟨347, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_102 :
    lm210b_evBoxOk 2 ⟨355, 363, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_103 :
    lm210b_evBoxOk 2 ⟨363, 371, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_104 :
    lm210b_evBoxOk 2 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_105 :
    lm210b_evBoxOk 2 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_106 :
    lm210b_evBoxOk 2 ⟨387, 395, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_107 :
    lm210b_evBoxOk 2 ⟨395, 403, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_108 :
    lm210b_evBoxOk 2 ⟨403, 411, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_109 :
    lm210b_evBoxOk 2 ⟨411, 419, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_110 :
    lm210b_evBoxOk 2 ⟨419, 427, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_111 :
    lm210b_evBoxOk 2 ⟨427, 435, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_112 :
    lm210b_evBoxOk 2 ⟨435, 443, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_113 :
    lm210b_evBoxOk 2 ⟨443, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_114 :
    lm210b_evBoxOk 2 ⟨451, 459, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_115 :
    lm210b_evBoxOk 2 ⟨459, 475, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_116 :
    lm210b_evBoxOk 2 ⟨475, 491, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_117 :
    lm210b_evBoxOk 2 ⟨491, 507, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_118 :
    lm210b_evBoxOk 2 ⟨507, 523, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_119 :
    lm210b_evBoxOk 2 ⟨523, 539, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_120 :
    lm210b_evBoxOk 2 ⟨539, 555, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_121 :
    lm210b_evBoxOk 2 ⟨555, 571, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_122 :
    lm210b_evBoxOk 2 ⟨571, 587, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_123 :
    lm210b_evBoxOk 2 ⟨587, 603, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_124 :
    lm210b_evBoxOk 2 ⟨603, 619, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_125 :
    lm210b_evBoxOk 2 ⟨619, 635, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_126 :
    lm210b_evBoxOk 2 ⟨635, 651, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_127 :
    lm210b_evBoxOk 2 ⟨651, 667, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_128 :
    lm210b_evBoxOk 2 ⟨667, 683, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_129 :
    lm210b_evBoxOk 2 ⟨683, 699, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_130 :
    lm210b_evBoxOk 2 ⟨699, 715, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_131 :
    lm210b_evBoxOk 2 ⟨715, 731, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_132 :
    lm210b_evBoxOk 2 ⟨731, 763, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_133 :
    lm210b_evBoxOk 2 ⟨763, 795, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_134 :
    lm210b_evBoxOk 2 ⟨795, 827, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_135 :
    lm210b_evBoxOk 2 ⟨827, 859, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_136 :
    lm210b_evBoxOk 2 ⟨859, 891, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_137 :
    lm210b_evBoxOk 2 ⟨891, 923, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_138 :
    lm210b_evBoxOk 2 ⟨923, 955, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_139 :
    lm210b_evBoxOk 2 ⟨955, 987, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_140 :
    lm210b_evBoxOk 2 ⟨987, 1019, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_141 :
    lm210b_evBoxOk 2 ⟨1019, 1051, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_142 :
    lm210b_evBoxOk 2 ⟨1051, 1083, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_143 :
    lm210b_evBoxOk 2 ⟨1083, 1115, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_144 :
    lm210b_evBoxOk 2 ⟨1115, 1147, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_145 :
    lm210b_evBoxOk 2 ⟨1147, 1179, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_146 :
    lm210b_evBoxOk 2 ⟨1179, 1211, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_147 :
    lm210b_evBoxOk 2 ⟨1211, 1243, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_148 :
    lm210b_evBoxOk 2 ⟨1243, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      215 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      3 1 (lm210b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_59 <|
  hr
private theorem lm210b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      539 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      215 32 (lm210b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_119 <|
  hr
private theorem lm210b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      539 32 lm210b_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev2_148 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      2 40 1
      3 1 lm210b_ev2_boxes = true :=
  lm210b_ev2_ok_s0 <|
  lm210b_ev2_ok_s1 <|
  lm210b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
