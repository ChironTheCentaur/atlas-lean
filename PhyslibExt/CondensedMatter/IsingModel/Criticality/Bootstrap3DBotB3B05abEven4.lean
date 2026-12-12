/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05abCore

/-!
# Mixed Even Chunk 4 for `[0.517,0.5184]x[1.2915,1.293]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b3b_05ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_05ab_ev8_0 :
    b3b_05ab_evBoxOk 8 ⟨288, 289, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_1 :
    b3b_05ab_evBoxOk 8 ⟨289, 290, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_2 :
    b3b_05ab_evBoxOk 8 ⟨145, 146, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_3 :
    b3b_05ab_evBoxOk 8 ⟨146, 147, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_4 :
    b3b_05ab_evBoxOk 8 ⟨147, 148, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_5 :
    b3b_05ab_evBoxOk 8 ⟨148, 149, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_6 :
    b3b_05ab_evBoxOk 8 ⟨149, 150, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_7 :
    b3b_05ab_evBoxOk 8 ⟨150, 151, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_8 :
    b3b_05ab_evBoxOk 8 ⟨151, 152, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_9 :
    b3b_05ab_evBoxOk 8 ⟨152, 153, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_10 :
    b3b_05ab_evBoxOk 8 ⟨153, 154, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_11 :
    b3b_05ab_evBoxOk 8 ⟨154, 155, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_12 :
    b3b_05ab_evBoxOk 8 ⟨155, 156, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_13 :
    b3b_05ab_evBoxOk 8 ⟨156, 157, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_14 :
    b3b_05ab_evBoxOk 8 ⟨157, 158, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_15 :
    b3b_05ab_evBoxOk 8 ⟨158, 159, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_16 :
    b3b_05ab_evBoxOk 8 ⟨159, 160, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_17 :
    b3b_05ab_evBoxOk 8 ⟨160, 161, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_18 :
    b3b_05ab_evBoxOk 8 ⟨161, 162, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_19 :
    b3b_05ab_evBoxOk 8 ⟨162, 163, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_20 :
    b3b_05ab_evBoxOk 8 ⟨163, 164, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_21 :
    b3b_05ab_evBoxOk 8 ⟨164, 165, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_22 :
    b3b_05ab_evBoxOk 8 ⟨330, 331, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_23 :
    b3b_05ab_evBoxOk 8 ⟨331, 332, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_24 :
    b3b_05ab_evBoxOk 8 ⟨166, 167, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_25 :
    b3b_05ab_evBoxOk 8 ⟨167, 168, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_26 :
    b3b_05ab_evBoxOk 8 ⟨168, 169, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_27 :
    b3b_05ab_evBoxOk 8 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_28 :
    b3b_05ab_evBoxOk 8 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_29 :
    b3b_05ab_evBoxOk 8 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_30 :
    b3b_05ab_evBoxOk 8 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_31 :
    b3b_05ab_evBoxOk 8 ⟨173, 174, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_32 :
    b3b_05ab_evBoxOk 8 ⟨174, 175, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_33 :
    b3b_05ab_evBoxOk 8 ⟨175, 176, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_34 :
    b3b_05ab_evBoxOk 8 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_35 :
    b3b_05ab_evBoxOk 8 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_36 :
    b3b_05ab_evBoxOk 8 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_37 :
    b3b_05ab_evBoxOk 8 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_38 :
    b3b_05ab_evBoxOk 8 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_39 :
    b3b_05ab_evBoxOk 8 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_40 :
    b3b_05ab_evBoxOk 8 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_41 :
    b3b_05ab_evBoxOk 8 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_42 :
    b3b_05ab_evBoxOk 8 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_43 :
    b3b_05ab_evBoxOk 8 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_44 :
    b3b_05ab_evBoxOk 8 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_45 :
    b3b_05ab_evBoxOk 8 ⟨187, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_46 :
    b3b_05ab_evBoxOk 8 ⟨189, 191, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_47 :
    b3b_05ab_evBoxOk 8 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_48 :
    b3b_05ab_evBoxOk 8 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_49 :
    b3b_05ab_evBoxOk 8 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_50 :
    b3b_05ab_evBoxOk 8 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_51 :
    b3b_05ab_evBoxOk 8 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_52 :
    b3b_05ab_evBoxOk 8 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_53 :
    b3b_05ab_evBoxOk 8 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_54 :
    b3b_05ab_evBoxOk 8 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_55 :
    b3b_05ab_evBoxOk 8 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_56 :
    b3b_05ab_evBoxOk 8 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_57 :
    b3b_05ab_evBoxOk 8 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_58 :
    b3b_05ab_evBoxOk 8 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_59 :
    b3b_05ab_evBoxOk 8 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_60 :
    b3b_05ab_evBoxOk 8 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_61 :
    b3b_05ab_evBoxOk 8 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_62 :
    b3b_05ab_evBoxOk 8 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_63 :
    b3b_05ab_evBoxOk 8 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_64 :
    b3b_05ab_evBoxOk 8 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_65 :
    b3b_05ab_evBoxOk 8 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_66 :
    b3b_05ab_evBoxOk 8 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_67 :
    b3b_05ab_evBoxOk 8 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_68 :
    b3b_05ab_evBoxOk 8 ⟨233, 237, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_69 :
    b3b_05ab_evBoxOk 8 ⟨237, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_70 :
    b3b_05ab_evBoxOk 8 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_71 :
    b3b_05ab_evBoxOk 8 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_72 :
    b3b_05ab_evBoxOk 8 ⟨249, 253, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_73 :
    b3b_05ab_evBoxOk 8 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_74 :
    b3b_05ab_evBoxOk 8 ⟨257, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_75 :
    b3b_05ab_evBoxOk 8 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_76 :
    b3b_05ab_evBoxOk 8 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_77 :
    b3b_05ab_evBoxOk 8 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_78 :
    b3b_05ab_evBoxOk 8 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_79 :
    b3b_05ab_evBoxOk 8 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_80 :
    b3b_05ab_evBoxOk 8 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_81 :
    b3b_05ab_evBoxOk 8 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_82 :
    b3b_05ab_evBoxOk 8 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_83 :
    b3b_05ab_evBoxOk 8 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_84 :
    b3b_05ab_evBoxOk 8 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_85 :
    b3b_05ab_evBoxOk 8 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_86 :
    b3b_05ab_evBoxOk 8 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_87 :
    b3b_05ab_evBoxOk 8 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_88 :
    b3b_05ab_evBoxOk 8 ⟨313, 321, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_89 :
    b3b_05ab_evBoxOk 8 ⟨321, 329, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_90 :
    b3b_05ab_evBoxOk 8 ⟨329, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_91 :
    b3b_05ab_evBoxOk 8 ⟨337, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_92 :
    b3b_05ab_evBoxOk 8 ⟨345, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_93 :
    b3b_05ab_evBoxOk 8 ⟨353, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_94 :
    b3b_05ab_evBoxOk 8 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_95 :
    b3b_05ab_evBoxOk 8 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_96 :
    b3b_05ab_evBoxOk 8 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_97 :
    b3b_05ab_evBoxOk 8 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_98 :
    b3b_05ab_evBoxOk 8 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_99 :
    b3b_05ab_evBoxOk 8 ⟨401, 409, 16, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_100 :
    b3b_05ab_evBoxOk 8 ⟨409, 417, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_101 :
    b3b_05ab_evBoxOk 8 ⟨417, 425, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_102 :
    b3b_05ab_evBoxOk 8 ⟨425, 433, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_103 :
    b3b_05ab_evBoxOk 8 ⟨433, 441, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_104 :
    b3b_05ab_evBoxOk 8 ⟨441, 449, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_105 :
    b3b_05ab_evBoxOk 8 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_106 :
    b3b_05ab_evBoxOk 8 ⟨457, 473, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_107 :
    b3b_05ab_evBoxOk 8 ⟨473, 489, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_108 :
    b3b_05ab_evBoxOk 8 ⟨489, 505, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_109 :
    b3b_05ab_evBoxOk 8 ⟨505, 521, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_110 :
    b3b_05ab_evBoxOk 8 ⟨521, 537, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_111 :
    b3b_05ab_evBoxOk 8 ⟨537, 553, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_112 :
    b3b_05ab_evBoxOk 8 ⟨553, 569, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_113 :
    b3b_05ab_evBoxOk 8 ⟨569, 585, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_114 :
    b3b_05ab_evBoxOk 8 ⟨585, 601, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_115 :
    b3b_05ab_evBoxOk 8 ⟨601, 617, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_116 :
    b3b_05ab_evBoxOk 8 ⟨617, 633, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_117 :
    b3b_05ab_evBoxOk 8 ⟨633, 649, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_118 :
    b3b_05ab_evBoxOk 8 ⟨649, 665, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_119 :
    b3b_05ab_evBoxOk 8 ⟨665, 681, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_120 :
    b3b_05ab_evBoxOk 8 ⟨681, 697, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_121 :
    b3b_05ab_evBoxOk 8 ⟨697, 713, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_122 :
    b3b_05ab_evBoxOk 8 ⟨713, 729, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_123 :
    b3b_05ab_evBoxOk 8 ⟨729, 745, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_124 :
    b3b_05ab_evBoxOk 8 ⟨745, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_05ab_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      217 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      9 1 (b3b_05ab_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_59 <|
  hr
private theorem b3b_05ab_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      681 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      217 16 (b3b_05ab_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_119 <|
  hr
private theorem b3b_05ab_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      681 16 b3b_05ab_ev8_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_05ab_ev8_124 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3b_05ab_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05ab_m11 b3b_05ab_m12 b3b_05ab_m22
      b3b_05ab_m11Col b3b_05ab_m12Col b3b_05ab_m22Col
      b3b_05ab_hsI b3b_05ab_hσI b3b_05ab_heI
      8 48 1
      9 1 b3b_05ab_ev8_boxes = true :=
  b3b_05ab_ev8_ok_s0 <|
  b3b_05ab_ev8_ok_s1 <|
  b3b_05ab_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
