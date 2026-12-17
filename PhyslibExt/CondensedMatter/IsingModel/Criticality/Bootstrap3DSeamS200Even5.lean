/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Even Chunk 5 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev10_0 :
    sms2_00_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_1 :
    sms2_00_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_2 :
    sms2_00_evBoxOk 10 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_3 :
    sms2_00_evBoxOk 10 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_4 :
    sms2_00_evBoxOk 10 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_5 :
    sms2_00_evBoxOk 10 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_6 :
    sms2_00_evBoxOk 10 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_7 :
    sms2_00_evBoxOk 10 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_8 :
    sms2_00_evBoxOk 10 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_9 :
    sms2_00_evBoxOk 10 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_10 :
    sms2_00_evBoxOk 10 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_11 :
    sms2_00_evBoxOk 10 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_12 :
    sms2_00_evBoxOk 10 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_13 :
    sms2_00_evBoxOk 10 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_14 :
    sms2_00_evBoxOk 10 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_15 :
    sms2_00_evBoxOk 10 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_16 :
    sms2_00_evBoxOk 10 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_17 :
    sms2_00_evBoxOk 10 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_18 :
    sms2_00_evBoxOk 10 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_19 :
    sms2_00_evBoxOk 10 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_20 :
    sms2_00_evBoxOk 10 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_21 :
    sms2_00_evBoxOk 10 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_22 :
    sms2_00_evBoxOk 10 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_23 :
    sms2_00_evBoxOk 10 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_24 :
    sms2_00_evBoxOk 10 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_25 :
    sms2_00_evBoxOk 10 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_26 :
    sms2_00_evBoxOk 10 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_27 :
    sms2_00_evBoxOk 10 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_28 :
    sms2_00_evBoxOk 10 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_29 :
    sms2_00_evBoxOk 10 ⟨205, 207, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_30 :
    sms2_00_evBoxOk 10 ⟨207, 209, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_31 :
    sms2_00_evBoxOk 10 ⟨209, 211, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_32 :
    sms2_00_evBoxOk 10 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_33 :
    sms2_00_evBoxOk 10 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_34 :
    sms2_00_evBoxOk 10 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_35 :
    sms2_00_evBoxOk 10 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_36 :
    sms2_00_evBoxOk 10 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_37 :
    sms2_00_evBoxOk 10 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_38 :
    sms2_00_evBoxOk 10 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_39 :
    sms2_00_evBoxOk 10 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_40 :
    sms2_00_evBoxOk 10 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_41 :
    sms2_00_evBoxOk 10 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_42 :
    sms2_00_evBoxOk 10 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_43 :
    sms2_00_evBoxOk 10 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_44 :
    sms2_00_evBoxOk 10 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_45 :
    sms2_00_evBoxOk 10 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_46 :
    sms2_00_evBoxOk 10 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_47 :
    sms2_00_evBoxOk 10 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_48 :
    sms2_00_evBoxOk 10 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_49 :
    sms2_00_evBoxOk 10 ⟨245, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_50 :
    sms2_00_evBoxOk 10 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_51 :
    sms2_00_evBoxOk 10 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_52 :
    sms2_00_evBoxOk 10 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_53 :
    sms2_00_evBoxOk 10 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_54 :
    sms2_00_evBoxOk 10 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_55 :
    sms2_00_evBoxOk 10 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_56 :
    sms2_00_evBoxOk 10 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_57 :
    sms2_00_evBoxOk 10 ⟨261, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_58 :
    sms2_00_evBoxOk 10 ⟨263, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_59 :
    sms2_00_evBoxOk 10 ⟨265, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_60 :
    sms2_00_evBoxOk 10 ⟨267, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_61 :
    sms2_00_evBoxOk 10 ⟨269, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_62 :
    sms2_00_evBoxOk 10 ⟨271, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_63 :
    sms2_00_evBoxOk 10 ⟨273, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_64 :
    sms2_00_evBoxOk 10 ⟨275, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_65 :
    sms2_00_evBoxOk 10 ⟨277, 281, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_66 :
    sms2_00_evBoxOk 10 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_67 :
    sms2_00_evBoxOk 10 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_68 :
    sms2_00_evBoxOk 10 ⟨289, 293, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_69 :
    sms2_00_evBoxOk 10 ⟨293, 297, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_70 :
    sms2_00_evBoxOk 10 ⟨297, 301, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_71 :
    sms2_00_evBoxOk 10 ⟨301, 305, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_72 :
    sms2_00_evBoxOk 10 ⟨305, 309, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_73 :
    sms2_00_evBoxOk 10 ⟨309, 313, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_74 :
    sms2_00_evBoxOk 10 ⟨313, 317, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_75 :
    sms2_00_evBoxOk 10 ⟨317, 321, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_76 :
    sms2_00_evBoxOk 10 ⟨321, 325, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_77 :
    sms2_00_evBoxOk 10 ⟨325, 329, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_78 :
    sms2_00_evBoxOk 10 ⟨329, 333, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_79 :
    sms2_00_evBoxOk 10 ⟨333, 337, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_80 :
    sms2_00_evBoxOk 10 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_81 :
    sms2_00_evBoxOk 10 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_82 :
    sms2_00_evBoxOk 10 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_83 :
    sms2_00_evBoxOk 10 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_84 :
    sms2_00_evBoxOk 10 ⟨353, 357, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_85 :
    sms2_00_evBoxOk 10 ⟨357, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_86 :
    sms2_00_evBoxOk 10 ⟨361, 365, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_87 :
    sms2_00_evBoxOk 10 ⟨365, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_88 :
    sms2_00_evBoxOk 10 ⟨369, 373, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_89 :
    sms2_00_evBoxOk 10 ⟨373, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_90 :
    sms2_00_evBoxOk 10 ⟨377, 381, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_91 :
    sms2_00_evBoxOk 10 ⟨381, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_92 :
    sms2_00_evBoxOk 10 ⟨385, 389, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_93 :
    sms2_00_evBoxOk 10 ⟨389, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_94 :
    sms2_00_evBoxOk 10 ⟨393, 397, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_95 :
    sms2_00_evBoxOk 10 ⟨397, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_96 :
    sms2_00_evBoxOk 10 ⟨401, 409, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_97 :
    sms2_00_evBoxOk 10 ⟨409, 417, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_98 :
    sms2_00_evBoxOk 10 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_99 :
    sms2_00_evBoxOk 10 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_100 :
    sms2_00_evBoxOk 10 ⟨433, 441, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_101 :
    sms2_00_evBoxOk 10 ⟨441, 449, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_102 :
    sms2_00_evBoxOk 10 ⟨449, 457, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_103 :
    sms2_00_evBoxOk 10 ⟨457, 465, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_104 :
    sms2_00_evBoxOk 10 ⟨465, 473, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_105 :
    sms2_00_evBoxOk 10 ⟨473, 481, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_106 :
    sms2_00_evBoxOk 10 ⟨481, 489, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_107 :
    sms2_00_evBoxOk 10 ⟨489, 497, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_108 :
    sms2_00_evBoxOk 10 ⟨497, 505, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_109 :
    sms2_00_evBoxOk 10 ⟨505, 513, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_110 :
    sms2_00_evBoxOk 10 ⟨513, 521, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_111 :
    sms2_00_evBoxOk 10 ⟨521, 529, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_112 :
    sms2_00_evBoxOk 10 ⟨529, 537, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_113 :
    sms2_00_evBoxOk 10 ⟨537, 545, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_114 :
    sms2_00_evBoxOk 10 ⟨545, 561, 16, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_115 :
    sms2_00_evBoxOk 10 ⟨561, 577, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_116 :
    sms2_00_evBoxOk 10 ⟨577, 593, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_117 :
    sms2_00_evBoxOk 10 ⟨593, 609, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_118 :
    sms2_00_evBoxOk 10 ⟨609, 625, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_119 :
    sms2_00_evBoxOk 10 ⟨625, 641, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_120 :
    sms2_00_evBoxOk 10 ⟨641, 657, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_121 :
    sms2_00_evBoxOk 10 ⟨657, 673, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_122 :
    sms2_00_evBoxOk 10 ⟨673, 689, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_123 :
    sms2_00_evBoxOk 10 ⟨689, 705, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_124 :
    sms2_00_evBoxOk 10 ⟨705, 721, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_125 :
    sms2_00_evBoxOk 10 ⟨721, 737, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_126 :
    sms2_00_evBoxOk 10 ⟨1474, 1505, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_127 :
    sms2_00_evBoxOk 10 ⟨1505, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      267 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      11 1 (sms2_00_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_59 <|
  hr
private theorem sms2_00_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      641 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      267 16 (sms2_00_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_119 <|
  hr
private theorem sms2_00_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      641 16 sms2_00_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev10_127 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms2_00_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      10 48 1
      11 1 sms2_00_ev10_boxes = true :=
  sms2_00_ev10_ok_s0 <|
  sms2_00_ev10_ok_s1 <|
  sms2_00_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
