/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba05aCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.315,1.3175]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7ba_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_05a_ev6_0 :
    m7ba_05a_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_1 :
    m7ba_05a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_2 :
    m7ba_05a_evBoxOk 6 ⟨225, 226, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_3 :
    m7ba_05a_evBoxOk 6 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_4 :
    m7ba_05a_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_5 :
    m7ba_05a_evBoxOk 6 ⟨228, 229, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_6 :
    m7ba_05a_evBoxOk 6 ⟨229, 230, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_7 :
    m7ba_05a_evBoxOk 6 ⟨115, 116, 16, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_8 :
    m7ba_05a_evBoxOk 6 ⟨116, 117, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_9 :
    m7ba_05a_evBoxOk 6 ⟨117, 118, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_10 :
    m7ba_05a_evBoxOk 6 ⟨118, 119, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_11 :
    m7ba_05a_evBoxOk 6 ⟨119, 120, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_12 :
    m7ba_05a_evBoxOk 6 ⟨120, 121, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_13 :
    m7ba_05a_evBoxOk 6 ⟨121, 122, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_14 :
    m7ba_05a_evBoxOk 6 ⟨122, 123, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_15 :
    m7ba_05a_evBoxOk 6 ⟨123, 124, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_16 :
    m7ba_05a_evBoxOk 6 ⟨124, 125, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_17 :
    m7ba_05a_evBoxOk 6 ⟨125, 126, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_18 :
    m7ba_05a_evBoxOk 6 ⟨126, 127, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_19 :
    m7ba_05a_evBoxOk 6 ⟨127, 128, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_20 :
    m7ba_05a_evBoxOk 6 ⟨128, 129, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_21 :
    m7ba_05a_evBoxOk 6 ⟨129, 130, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_22 :
    m7ba_05a_evBoxOk 6 ⟨130, 131, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_23 :
    m7ba_05a_evBoxOk 6 ⟨131, 132, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_24 :
    m7ba_05a_evBoxOk 6 ⟨132, 133, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_25 :
    m7ba_05a_evBoxOk 6 ⟨133, 134, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_26 :
    m7ba_05a_evBoxOk 6 ⟨134, 135, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_27 :
    m7ba_05a_evBoxOk 6 ⟨135, 136, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_28 :
    m7ba_05a_evBoxOk 6 ⟨136, 137, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_29 :
    m7ba_05a_evBoxOk 6 ⟨137, 138, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_30 :
    m7ba_05a_evBoxOk 6 ⟨138, 139, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_31 :
    m7ba_05a_evBoxOk 6 ⟨139, 140, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_32 :
    m7ba_05a_evBoxOk 6 ⟨140, 141, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_33 :
    m7ba_05a_evBoxOk 6 ⟨141, 142, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_34 :
    m7ba_05a_evBoxOk 6 ⟨142, 143, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_35 :
    m7ba_05a_evBoxOk 6 ⟨143, 144, 16, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_36 :
    m7ba_05a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_37 :
    m7ba_05a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_38 :
    m7ba_05a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_39 :
    m7ba_05a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_40 :
    m7ba_05a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_41 :
    m7ba_05a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_42 :
    m7ba_05a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_43 :
    m7ba_05a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_44 :
    m7ba_05a_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_45 :
    m7ba_05a_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_46 :
    m7ba_05a_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_47 :
    m7ba_05a_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_48 :
    m7ba_05a_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_49 :
    m7ba_05a_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_50 :
    m7ba_05a_evBoxOk 6 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_51 :
    m7ba_05a_evBoxOk 6 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_52 :
    m7ba_05a_evBoxOk 6 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_53 :
    m7ba_05a_evBoxOk 6 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_54 :
    m7ba_05a_evBoxOk 6 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_55 :
    m7ba_05a_evBoxOk 6 ⟨307, 308, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_56 :
    m7ba_05a_evBoxOk 6 ⟨308, 309, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_57 :
    m7ba_05a_evBoxOk 6 ⟨309, 310, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_58 :
    m7ba_05a_evBoxOk 6 ⟨310, 311, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_59 :
    m7ba_05a_evBoxOk 6 ⟨311, 312, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_60 :
    m7ba_05a_evBoxOk 6 ⟨312, 313, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_61 :
    m7ba_05a_evBoxOk 6 ⟨313, 314, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_62 :
    m7ba_05a_evBoxOk 6 ⟨314, 315, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_63 :
    m7ba_05a_evBoxOk 6 ⟨315, 316, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_64 :
    m7ba_05a_evBoxOk 6 ⟨316, 317, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_65 :
    m7ba_05a_evBoxOk 6 ⟨317, 318, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_66 :
    m7ba_05a_evBoxOk 6 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_67 :
    m7ba_05a_evBoxOk 6 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_68 :
    m7ba_05a_evBoxOk 6 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_69 :
    m7ba_05a_evBoxOk 6 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_70 :
    m7ba_05a_evBoxOk 6 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_71 :
    m7ba_05a_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_72 :
    m7ba_05a_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_73 :
    m7ba_05a_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_74 :
    m7ba_05a_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_75 :
    m7ba_05a_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_76 :
    m7ba_05a_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_77 :
    m7ba_05a_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_78 :
    m7ba_05a_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_79 :
    m7ba_05a_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_80 :
    m7ba_05a_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_81 :
    m7ba_05a_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_82 :
    m7ba_05a_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_83 :
    m7ba_05a_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_84 :
    m7ba_05a_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_85 :
    m7ba_05a_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_86 :
    m7ba_05a_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_87 :
    m7ba_05a_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_88 :
    m7ba_05a_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_89 :
    m7ba_05a_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_90 :
    m7ba_05a_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_91 :
    m7ba_05a_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_92 :
    m7ba_05a_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_93 :
    m7ba_05a_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_94 :
    m7ba_05a_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_95 :
    m7ba_05a_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_96 :
    m7ba_05a_evBoxOk 6 ⟨348, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_97 :
    m7ba_05a_evBoxOk 6 ⟨349, 351, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_98 :
    m7ba_05a_evBoxOk 6 ⟨351, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_99 :
    m7ba_05a_evBoxOk 6 ⟨353, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_100 :
    m7ba_05a_evBoxOk 6 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_101 :
    m7ba_05a_evBoxOk 6 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_102 :
    m7ba_05a_evBoxOk 6 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_103 :
    m7ba_05a_evBoxOk 6 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_104 :
    m7ba_05a_evBoxOk 6 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_105 :
    m7ba_05a_evBoxOk 6 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_106 :
    m7ba_05a_evBoxOk 6 ⟨367, 369, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_107 :
    m7ba_05a_evBoxOk 6 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_108 :
    m7ba_05a_evBoxOk 6 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_109 :
    m7ba_05a_evBoxOk 6 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_110 :
    m7ba_05a_evBoxOk 6 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_111 :
    m7ba_05a_evBoxOk 6 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_112 :
    m7ba_05a_evBoxOk 6 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_113 :
    m7ba_05a_evBoxOk 6 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_114 :
    m7ba_05a_evBoxOk 6 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_115 :
    m7ba_05a_evBoxOk 6 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_116 :
    m7ba_05a_evBoxOk 6 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_117 :
    m7ba_05a_evBoxOk 6 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_118 :
    m7ba_05a_evBoxOk 6 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_119 :
    m7ba_05a_evBoxOk 6 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_120 :
    m7ba_05a_evBoxOk 6 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_121 :
    m7ba_05a_evBoxOk 6 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_122 :
    m7ba_05a_evBoxOk 6 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_123 :
    m7ba_05a_evBoxOk 6 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_124 :
    m7ba_05a_evBoxOk 6 ⟨403, 407, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_125 :
    m7ba_05a_evBoxOk 6 ⟨407, 411, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_126 :
    m7ba_05a_evBoxOk 6 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_127 :
    m7ba_05a_evBoxOk 6 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_128 :
    m7ba_05a_evBoxOk 6 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_129 :
    m7ba_05a_evBoxOk 6 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_130 :
    m7ba_05a_evBoxOk 6 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_131 :
    m7ba_05a_evBoxOk 6 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_132 :
    m7ba_05a_evBoxOk 6 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_133 :
    m7ba_05a_evBoxOk 6 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_134 :
    m7ba_05a_evBoxOk 6 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_135 :
    m7ba_05a_evBoxOk 6 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_136 :
    m7ba_05a_evBoxOk 6 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_137 :
    m7ba_05a_evBoxOk 6 ⟨455, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_138 :
    m7ba_05a_evBoxOk 6 ⟨459, 463, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_139 :
    m7ba_05a_evBoxOk 6 ⟨463, 467, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_140 :
    m7ba_05a_evBoxOk 6 ⟨467, 471, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_141 :
    m7ba_05a_evBoxOk 6 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_142 :
    m7ba_05a_evBoxOk 6 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_143 :
    m7ba_05a_evBoxOk 6 ⟨479, 483, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_144 :
    m7ba_05a_evBoxOk 6 ⟨483, 487, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_145 :
    m7ba_05a_evBoxOk 6 ⟨487, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_146 :
    m7ba_05a_evBoxOk 6 ⟨491, 499, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_147 :
    m7ba_05a_evBoxOk 6 ⟨499, 507, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_148 :
    m7ba_05a_evBoxOk 6 ⟨507, 515, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_149 :
    m7ba_05a_evBoxOk 6 ⟨515, 523, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_150 :
    m7ba_05a_evBoxOk 6 ⟨523, 531, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_151 :
    m7ba_05a_evBoxOk 6 ⟨531, 539, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_152 :
    m7ba_05a_evBoxOk 6 ⟨539, 547, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_153 :
    m7ba_05a_evBoxOk 6 ⟨547, 555, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_154 :
    m7ba_05a_evBoxOk 6 ⟨555, 563, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_155 :
    m7ba_05a_evBoxOk 6 ⟨563, 571, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_156 :
    m7ba_05a_evBoxOk 6 ⟨571, 579, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_157 :
    m7ba_05a_evBoxOk 6 ⟨579, 587, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_158 :
    m7ba_05a_evBoxOk 6 ⟨587, 595, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_159 :
    m7ba_05a_evBoxOk 6 ⟨595, 603, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_160 :
    m7ba_05a_evBoxOk 6 ⟨603, 611, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_161 :
    m7ba_05a_evBoxOk 6 ⟨611, 619, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_162 :
    m7ba_05a_evBoxOk 6 ⟨619, 627, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_163 :
    m7ba_05a_evBoxOk 6 ⟨627, 635, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_164 :
    m7ba_05a_evBoxOk 6 ⟨635, 643, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_165 :
    m7ba_05a_evBoxOk 6 ⟨643, 659, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_166 :
    m7ba_05a_evBoxOk 6 ⟨659, 675, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_167 :
    m7ba_05a_evBoxOk 6 ⟨675, 691, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_168 :
    m7ba_05a_evBoxOk 6 ⟨691, 707, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_169 :
    m7ba_05a_evBoxOk 6 ⟨707, 723, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_170 :
    m7ba_05a_evBoxOk 6 ⟨723, 739, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_171 :
    m7ba_05a_evBoxOk 6 ⟨739, 755, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_172 :
    m7ba_05a_evBoxOk 6 ⟨755, 771, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_173 :
    m7ba_05a_evBoxOk 6 ⟨771, 787, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_174 :
    m7ba_05a_evBoxOk 6 ⟨787, 803, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_175 :
    m7ba_05a_evBoxOk 6 ⟨803, 819, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_176 :
    m7ba_05a_evBoxOk 6 ⟨819, 835, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_177 :
    m7ba_05a_evBoxOk 6 ⟨835, 851, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_178 :
    m7ba_05a_evBoxOk 6 ⟨851, 867, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_179 :
    m7ba_05a_evBoxOk 6 ⟨867, 883, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_180 :
    m7ba_05a_evBoxOk 6 ⟨883, 899, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_181 :
    m7ba_05a_evBoxOk 6 ⟨899, 915, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_182 :
    m7ba_05a_evBoxOk 6 ⟨915, 931, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_183 :
    m7ba_05a_evBoxOk 6 ⟨931, 947, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_184 :
    m7ba_05a_evBoxOk 6 ⟨947, 979, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_185 :
    m7ba_05a_evBoxOk 6 ⟨979, 1011, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_186 :
    m7ba_05a_evBoxOk 6 ⟨1011, 1043, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_187 :
    m7ba_05a_evBoxOk 6 ⟨1043, 1075, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_188 :
    m7ba_05a_evBoxOk 6 ⟨1075, 1107, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_189 :
    m7ba_05a_evBoxOk 6 ⟨1107, 1139, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_190 :
    m7ba_05a_evBoxOk 6 ⟨1139, 1171, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_191 :
    m7ba_05a_evBoxOk 6 ⟨1171, 1203, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_192 :
    m7ba_05a_evBoxOk 6 ⟨1203, 1235, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_193 :
    m7ba_05a_evBoxOk 6 ⟨1235, 1267, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_194 :
    m7ba_05a_evBoxOk 6 ⟨1267, 1299, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_195 :
    m7ba_05a_evBoxOk 6 ⟨1299, 1331, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_196 :
    m7ba_05a_evBoxOk 6 ⟨1331, 1363, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_197 :
    m7ba_05a_evBoxOk 6 ⟨1363, 1395, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_198 :
    m7ba_05a_evBoxOk 6 ⟨1395, 1427, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_199 :
    m7ba_05a_evBoxOk 6 ⟨1427, 1459, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_200 :
    m7ba_05a_evBoxOk 6 ⟨1459, 1491, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_201 :
    m7ba_05a_evBoxOk 6 ⟨1491, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_05a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      312 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      7 1 (m7ba_05a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_59 <|
  hr
private theorem m7ba_05a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      395 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      312 32 (m7ba_05a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_119 <|
  hr
private theorem m7ba_05a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      883 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      395 32 (m7ba_05a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_179 <|
  hr
private theorem m7ba_05a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      883 32 m7ba_05a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_05a_ev6_201 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7ba_05a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_05a_m11 m7ba_05a_m12 m7ba_05a_m22
      m7ba_05a_m11Col m7ba_05a_m12Col m7ba_05a_m22Col
      m7ba_05a_hsI m7ba_05a_hσI m7ba_05a_heI
      6 48 1
      7 1 m7ba_05a_ev6_boxes = true :=
  m7ba_05a_ev6_ok_s0 <|
  m7ba_05a_ev6_ok_s1 <|
  m7ba_05a_ev6_ok_s2 <|
  m7ba_05a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
