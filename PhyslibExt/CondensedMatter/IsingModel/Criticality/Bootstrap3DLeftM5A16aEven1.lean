/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A16aCore

/-!
# Mixed Even Chunk 1 for `[0.5105,0.512]x[1.22,1.225]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m5a_16a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_16a_ev2_0 :
    m5a_16a_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_1 :
    m5a_16a_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_2 :
    m5a_16a_evBoxOk 2 ⟨99, 101, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_3 :
    m5a_16a_evBoxOk 2 ⟨101, 103, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_4 :
    m5a_16a_evBoxOk 2 ⟨103, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_5 :
    m5a_16a_evBoxOk 2 ⟨105, 107, 32, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_6 :
    m5a_16a_evBoxOk 2 ⟨107, 109, 32, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_7 :
    m5a_16a_evBoxOk 2 ⟨109, 111, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_8 :
    m5a_16a_evBoxOk 2 ⟨111, 113, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_9 :
    m5a_16a_evBoxOk 2 ⟨113, 115, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_10 :
    m5a_16a_evBoxOk 2 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_11 :
    m5a_16a_evBoxOk 2 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_12 :
    m5a_16a_evBoxOk 2 ⟨119, 121, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_13 :
    m5a_16a_evBoxOk 2 ⟨121, 123, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_14 :
    m5a_16a_evBoxOk 2 ⟨123, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_15 :
    m5a_16a_evBoxOk 2 ⟨125, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_16 :
    m5a_16a_evBoxOk 2 ⟨127, 129, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_17 :
    m5a_16a_evBoxOk 2 ⟨129, 131, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_18 :
    m5a_16a_evBoxOk 2 ⟨131, 133, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_19 :
    m5a_16a_evBoxOk 2 ⟨133, 135, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_20 :
    m5a_16a_evBoxOk 2 ⟨135, 137, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_21 :
    m5a_16a_evBoxOk 2 ⟨137, 139, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_22 :
    m5a_16a_evBoxOk 2 ⟨139, 141, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_23 :
    m5a_16a_evBoxOk 2 ⟨141, 143, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_24 :
    m5a_16a_evBoxOk 2 ⟨143, 145, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_25 :
    m5a_16a_evBoxOk 2 ⟨145, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_26 :
    m5a_16a_evBoxOk 2 ⟨147, 149, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_27 :
    m5a_16a_evBoxOk 2 ⟨149, 151, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_28 :
    m5a_16a_evBoxOk 2 ⟨151, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_29 :
    m5a_16a_evBoxOk 2 ⟨153, 155, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_30 :
    m5a_16a_evBoxOk 2 ⟨155, 157, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_31 :
    m5a_16a_evBoxOk 2 ⟨157, 159, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_32 :
    m5a_16a_evBoxOk 2 ⟨159, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_33 :
    m5a_16a_evBoxOk 2 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_34 :
    m5a_16a_evBoxOk 2 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_35 :
    m5a_16a_evBoxOk 2 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_36 :
    m5a_16a_evBoxOk 2 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_37 :
    m5a_16a_evBoxOk 2 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_38 :
    m5a_16a_evBoxOk 2 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_39 :
    m5a_16a_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_40 :
    m5a_16a_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_41 :
    m5a_16a_evBoxOk 2 ⟨177, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_42 :
    m5a_16a_evBoxOk 2 ⟨179, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_43 :
    m5a_16a_evBoxOk 2 ⟨181, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_44 :
    m5a_16a_evBoxOk 2 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_45 :
    m5a_16a_evBoxOk 2 ⟨185, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_46 :
    m5a_16a_evBoxOk 2 ⟨187, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_47 :
    m5a_16a_evBoxOk 2 ⟨189, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_48 :
    m5a_16a_evBoxOk 2 ⟨191, 193, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_49 :
    m5a_16a_evBoxOk 2 ⟨193, 195, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_50 :
    m5a_16a_evBoxOk 2 ⟨195, 197, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_51 :
    m5a_16a_evBoxOk 2 ⟨197, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_52 :
    m5a_16a_evBoxOk 2 ⟨199, 201, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_53 :
    m5a_16a_evBoxOk 2 ⟨201, 203, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_54 :
    m5a_16a_evBoxOk 2 ⟨203, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_55 :
    m5a_16a_evBoxOk 2 ⟨205, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_56 :
    m5a_16a_evBoxOk 2 ⟨207, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_57 :
    m5a_16a_evBoxOk 2 ⟨209, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_58 :
    m5a_16a_evBoxOk 2 ⟨211, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_59 :
    m5a_16a_evBoxOk 2 ⟨213, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_60 :
    m5a_16a_evBoxOk 2 ⟨215, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_61 :
    m5a_16a_evBoxOk 2 ⟨217, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_62 :
    m5a_16a_evBoxOk 2 ⟨219, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_63 :
    m5a_16a_evBoxOk 2 ⟨221, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_64 :
    m5a_16a_evBoxOk 2 ⟨223, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_65 :
    m5a_16a_evBoxOk 2 ⟨225, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_66 :
    m5a_16a_evBoxOk 2 ⟨227, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_67 :
    m5a_16a_evBoxOk 2 ⟨229, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_68 :
    m5a_16a_evBoxOk 2 ⟨231, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_69 :
    m5a_16a_evBoxOk 2 ⟨233, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_70 :
    m5a_16a_evBoxOk 2 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_71 :
    m5a_16a_evBoxOk 2 ⟨237, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_72 :
    m5a_16a_evBoxOk 2 ⟨239, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_73 :
    m5a_16a_evBoxOk 2 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_74 :
    m5a_16a_evBoxOk 2 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_75 :
    m5a_16a_evBoxOk 2 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_76 :
    m5a_16a_evBoxOk 2 ⟨247, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_77 :
    m5a_16a_evBoxOk 2 ⟨249, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_78 :
    m5a_16a_evBoxOk 2 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_79 :
    m5a_16a_evBoxOk 2 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_80 :
    m5a_16a_evBoxOk 2 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_81 :
    m5a_16a_evBoxOk 2 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_82 :
    m5a_16a_evBoxOk 2 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_83 :
    m5a_16a_evBoxOk 2 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_84 :
    m5a_16a_evBoxOk 2 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_85 :
    m5a_16a_evBoxOk 2 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_86 :
    m5a_16a_evBoxOk 2 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_87 :
    m5a_16a_evBoxOk 2 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_88 :
    m5a_16a_evBoxOk 2 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_89 :
    m5a_16a_evBoxOk 2 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_90 :
    m5a_16a_evBoxOk 2 ⟨275, 277, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_91 :
    m5a_16a_evBoxOk 2 ⟨277, 281, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_92 :
    m5a_16a_evBoxOk 2 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_93 :
    m5a_16a_evBoxOk 2 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_94 :
    m5a_16a_evBoxOk 2 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_95 :
    m5a_16a_evBoxOk 2 ⟨293, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_96 :
    m5a_16a_evBoxOk 2 ⟨297, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_97 :
    m5a_16a_evBoxOk 2 ⟨301, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_98 :
    m5a_16a_evBoxOk 2 ⟨305, 309, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_99 :
    m5a_16a_evBoxOk 2 ⟨309, 313, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_100 :
    m5a_16a_evBoxOk 2 ⟨313, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_101 :
    m5a_16a_evBoxOk 2 ⟨317, 321, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_102 :
    m5a_16a_evBoxOk 2 ⟨321, 325, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_103 :
    m5a_16a_evBoxOk 2 ⟨325, 329, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_104 :
    m5a_16a_evBoxOk 2 ⟨329, 337, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_105 :
    m5a_16a_evBoxOk 2 ⟨337, 345, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_106 :
    m5a_16a_evBoxOk 2 ⟨345, 353, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_107 :
    m5a_16a_evBoxOk 2 ⟨353, 361, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_108 :
    m5a_16a_evBoxOk 2 ⟨361, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_109 :
    m5a_16a_evBoxOk 2 ⟨369, 377, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_110 :
    m5a_16a_evBoxOk 2 ⟨377, 385, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_111 :
    m5a_16a_evBoxOk 2 ⟨385, 393, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_112 :
    m5a_16a_evBoxOk 2 ⟨393, 401, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_113 :
    m5a_16a_evBoxOk 2 ⟨401, 409, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_114 :
    m5a_16a_evBoxOk 2 ⟨409, 417, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_115 :
    m5a_16a_evBoxOk 2 ⟨417, 425, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_116 :
    m5a_16a_evBoxOk 2 ⟨425, 433, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_117 :
    m5a_16a_evBoxOk 2 ⟨433, 449, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_118 :
    m5a_16a_evBoxOk 2 ⟨449, 465, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_119 :
    m5a_16a_evBoxOk 2 ⟨465, 481, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_120 :
    m5a_16a_evBoxOk 2 ⟨481, 497, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_121 :
    m5a_16a_evBoxOk 2 ⟨497, 513, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_122 :
    m5a_16a_evBoxOk 2 ⟨513, 529, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_123 :
    m5a_16a_evBoxOk 2 ⟨529, 545, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_124 :
    m5a_16a_evBoxOk 2 ⟨545, 561, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_125 :
    m5a_16a_evBoxOk 2 ⟨561, 577, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_126 :
    m5a_16a_evBoxOk 2 ⟨577, 593, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_127 :
    m5a_16a_evBoxOk 2 ⟨593, 609, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_128 :
    m5a_16a_evBoxOk 2 ⟨609, 625, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_129 :
    m5a_16a_evBoxOk 2 ⟨625, 641, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_130 :
    m5a_16a_evBoxOk 2 ⟨641, 657, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_131 :
    m5a_16a_evBoxOk 2 ⟨657, 673, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_132 :
    m5a_16a_evBoxOk 2 ⟨673, 705, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_133 :
    m5a_16a_evBoxOk 2 ⟨705, 737, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_134 :
    m5a_16a_evBoxOk 2 ⟨737, 769, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_135 :
    m5a_16a_evBoxOk 2 ⟨769, 801, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_136 :
    m5a_16a_evBoxOk 2 ⟨801, 833, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_137 :
    m5a_16a_evBoxOk 2 ⟨833, 865, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_138 :
    m5a_16a_evBoxOk 2 ⟨865, 897, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_139 :
    m5a_16a_evBoxOk 2 ⟨897, 929, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_140 :
    m5a_16a_evBoxOk 2 ⟨929, 961, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_141 :
    m5a_16a_evBoxOk 2 ⟨961, 993, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_142 :
    m5a_16a_evBoxOk 2 ⟨993, 1025, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_143 :
    m5a_16a_evBoxOk 2 ⟨1025, 1057, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_144 :
    m5a_16a_evBoxOk 2 ⟨1057, 1089, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_145 :
    m5a_16a_evBoxOk 2 ⟨1089, 1121, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_146 :
    m5a_16a_evBoxOk 2 ⟨1121, 1153, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_147 :
    m5a_16a_evBoxOk 2 ⟨1153, 1185, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_148 :
    m5a_16a_evBoxOk 2 ⟨1185, 1217, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_149 :
    m5a_16a_evBoxOk 2 ⟨1217, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_16a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      215 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      3 1 (m5a_16a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_59 <|
  hr
private theorem m5a_16a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      481 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      215 32 (m5a_16a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_119 <|
  hr
private theorem m5a_16a_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      481 32 m5a_16a_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16a_ev2_149 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_16a_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16a_m11 m5a_16a_m12 m5a_16a_m22
      m5a_16a_m11Col m5a_16a_m12Col m5a_16a_m22Col
      m5a_16a_hsI m5a_16a_hσI m5a_16a_heI
      2 40 1
      3 1 m5a_16a_ev2_boxes = true :=
  m5a_16a_ev2_ok_s0 <|
  m5a_16a_ev2_ok_s1 <|
  m5a_16a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
