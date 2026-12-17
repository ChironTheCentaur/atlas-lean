/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo00bCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.336875,1.33875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bblo_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_00b_ev6_0 :
    m7bblo_00b_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_1 :
    m7bblo_00b_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_2 :
    m7bblo_00b_evBoxOk 6 ⟨225, 226, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_3 :
    m7bblo_00b_evBoxOk 6 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_4 :
    m7bblo_00b_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_5 :
    m7bblo_00b_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_6 :
    m7bblo_00b_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_7 :
    m7bblo_00b_evBoxOk 6 ⟨230, 231, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_8 :
    m7bblo_00b_evBoxOk 6 ⟨231, 232, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_9 :
    m7bblo_00b_evBoxOk 6 ⟨116, 117, 16, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_10 :
    m7bblo_00b_evBoxOk 6 ⟨117, 118, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_11 :
    m7bblo_00b_evBoxOk 6 ⟨118, 119, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_12 :
    m7bblo_00b_evBoxOk 6 ⟨119, 120, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_13 :
    m7bblo_00b_evBoxOk 6 ⟨120, 121, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_14 :
    m7bblo_00b_evBoxOk 6 ⟨121, 122, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_15 :
    m7bblo_00b_evBoxOk 6 ⟨122, 123, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_16 :
    m7bblo_00b_evBoxOk 6 ⟨123, 124, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_17 :
    m7bblo_00b_evBoxOk 6 ⟨124, 125, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_18 :
    m7bblo_00b_evBoxOk 6 ⟨125, 126, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_19 :
    m7bblo_00b_evBoxOk 6 ⟨126, 127, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_20 :
    m7bblo_00b_evBoxOk 6 ⟨127, 128, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_21 :
    m7bblo_00b_evBoxOk 6 ⟨128, 129, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_22 :
    m7bblo_00b_evBoxOk 6 ⟨129, 130, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_23 :
    m7bblo_00b_evBoxOk 6 ⟨130, 131, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_24 :
    m7bblo_00b_evBoxOk 6 ⟨131, 132, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_25 :
    m7bblo_00b_evBoxOk 6 ⟨132, 133, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_26 :
    m7bblo_00b_evBoxOk 6 ⟨133, 134, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_27 :
    m7bblo_00b_evBoxOk 6 ⟨134, 135, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_28 :
    m7bblo_00b_evBoxOk 6 ⟨135, 136, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_29 :
    m7bblo_00b_evBoxOk 6 ⟨136, 137, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_30 :
    m7bblo_00b_evBoxOk 6 ⟨137, 138, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_31 :
    m7bblo_00b_evBoxOk 6 ⟨138, 139, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_32 :
    m7bblo_00b_evBoxOk 6 ⟨139, 140, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_33 :
    m7bblo_00b_evBoxOk 6 ⟨140, 141, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_34 :
    m7bblo_00b_evBoxOk 6 ⟨141, 142, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_35 :
    m7bblo_00b_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_36 :
    m7bblo_00b_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_37 :
    m7bblo_00b_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_38 :
    m7bblo_00b_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_39 :
    m7bblo_00b_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_40 :
    m7bblo_00b_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_41 :
    m7bblo_00b_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_42 :
    m7bblo_00b_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_43 :
    m7bblo_00b_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_44 :
    m7bblo_00b_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_45 :
    m7bblo_00b_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_46 :
    m7bblo_00b_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_47 :
    m7bblo_00b_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_48 :
    m7bblo_00b_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_49 :
    m7bblo_00b_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_50 :
    m7bblo_00b_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_51 :
    m7bblo_00b_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_52 :
    m7bblo_00b_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_53 :
    m7bblo_00b_evBoxOk 6 ⟨302, 303, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_54 :
    m7bblo_00b_evBoxOk 6 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_55 :
    m7bblo_00b_evBoxOk 6 ⟨304, 305, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_56 :
    m7bblo_00b_evBoxOk 6 ⟨305, 306, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_57 :
    m7bblo_00b_evBoxOk 6 ⟨306, 307, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_58 :
    m7bblo_00b_evBoxOk 6 ⟨307, 308, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_59 :
    m7bblo_00b_evBoxOk 6 ⟨308, 309, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_60 :
    m7bblo_00b_evBoxOk 6 ⟨309, 310, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_61 :
    m7bblo_00b_evBoxOk 6 ⟨310, 311, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_62 :
    m7bblo_00b_evBoxOk 6 ⟨311, 312, 32, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_63 :
    m7bblo_00b_evBoxOk 6 ⟨312, 313, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_64 :
    m7bblo_00b_evBoxOk 6 ⟨313, 314, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_65 :
    m7bblo_00b_evBoxOk 6 ⟨314, 315, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_66 :
    m7bblo_00b_evBoxOk 6 ⟨315, 316, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_67 :
    m7bblo_00b_evBoxOk 6 ⟨316, 317, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_68 :
    m7bblo_00b_evBoxOk 6 ⟨317, 318, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_69 :
    m7bblo_00b_evBoxOk 6 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_70 :
    m7bblo_00b_evBoxOk 6 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_71 :
    m7bblo_00b_evBoxOk 6 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_72 :
    m7bblo_00b_evBoxOk 6 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_73 :
    m7bblo_00b_evBoxOk 6 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_74 :
    m7bblo_00b_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_75 :
    m7bblo_00b_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_76 :
    m7bblo_00b_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_77 :
    m7bblo_00b_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_78 :
    m7bblo_00b_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_79 :
    m7bblo_00b_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_80 :
    m7bblo_00b_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_81 :
    m7bblo_00b_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_82 :
    m7bblo_00b_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_83 :
    m7bblo_00b_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_84 :
    m7bblo_00b_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_85 :
    m7bblo_00b_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_86 :
    m7bblo_00b_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_87 :
    m7bblo_00b_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_88 :
    m7bblo_00b_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_89 :
    m7bblo_00b_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_90 :
    m7bblo_00b_evBoxOk 6 ⟨339, 340, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_91 :
    m7bblo_00b_evBoxOk 6 ⟨340, 341, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_92 :
    m7bblo_00b_evBoxOk 6 ⟨341, 343, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_93 :
    m7bblo_00b_evBoxOk 6 ⟨343, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_94 :
    m7bblo_00b_evBoxOk 6 ⟨345, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_95 :
    m7bblo_00b_evBoxOk 6 ⟨347, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_96 :
    m7bblo_00b_evBoxOk 6 ⟨349, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_97 :
    m7bblo_00b_evBoxOk 6 ⟨351, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_98 :
    m7bblo_00b_evBoxOk 6 ⟨353, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_99 :
    m7bblo_00b_evBoxOk 6 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_100 :
    m7bblo_00b_evBoxOk 6 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_101 :
    m7bblo_00b_evBoxOk 6 ⟨359, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_102 :
    m7bblo_00b_evBoxOk 6 ⟨361, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_103 :
    m7bblo_00b_evBoxOk 6 ⟨363, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_104 :
    m7bblo_00b_evBoxOk 6 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_105 :
    m7bblo_00b_evBoxOk 6 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_106 :
    m7bblo_00b_evBoxOk 6 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_107 :
    m7bblo_00b_evBoxOk 6 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_108 :
    m7bblo_00b_evBoxOk 6 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_109 :
    m7bblo_00b_evBoxOk 6 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_110 :
    m7bblo_00b_evBoxOk 6 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_111 :
    m7bblo_00b_evBoxOk 6 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_112 :
    m7bblo_00b_evBoxOk 6 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_113 :
    m7bblo_00b_evBoxOk 6 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_114 :
    m7bblo_00b_evBoxOk 6 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_115 :
    m7bblo_00b_evBoxOk 6 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_116 :
    m7bblo_00b_evBoxOk 6 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_117 :
    m7bblo_00b_evBoxOk 6 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_118 :
    m7bblo_00b_evBoxOk 6 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_119 :
    m7bblo_00b_evBoxOk 6 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_120 :
    m7bblo_00b_evBoxOk 6 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_121 :
    m7bblo_00b_evBoxOk 6 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_122 :
    m7bblo_00b_evBoxOk 6 ⟨401, 405, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_123 :
    m7bblo_00b_evBoxOk 6 ⟨405, 409, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_124 :
    m7bblo_00b_evBoxOk 6 ⟨409, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_125 :
    m7bblo_00b_evBoxOk 6 ⟨413, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_126 :
    m7bblo_00b_evBoxOk 6 ⟨417, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_127 :
    m7bblo_00b_evBoxOk 6 ⟨421, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_128 :
    m7bblo_00b_evBoxOk 6 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_129 :
    m7bblo_00b_evBoxOk 6 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_130 :
    m7bblo_00b_evBoxOk 6 ⟨433, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_131 :
    m7bblo_00b_evBoxOk 6 ⟨437, 441, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_132 :
    m7bblo_00b_evBoxOk 6 ⟨441, 445, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_133 :
    m7bblo_00b_evBoxOk 6 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_134 :
    m7bblo_00b_evBoxOk 6 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_135 :
    m7bblo_00b_evBoxOk 6 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_136 :
    m7bblo_00b_evBoxOk 6 ⟨457, 461, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_137 :
    m7bblo_00b_evBoxOk 6 ⟨461, 465, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_138 :
    m7bblo_00b_evBoxOk 6 ⟨465, 469, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_139 :
    m7bblo_00b_evBoxOk 6 ⟨469, 473, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_140 :
    m7bblo_00b_evBoxOk 6 ⟨473, 477, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_141 :
    m7bblo_00b_evBoxOk 6 ⟨477, 481, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_142 :
    m7bblo_00b_evBoxOk 6 ⟨481, 485, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_143 :
    m7bblo_00b_evBoxOk 6 ⟨485, 489, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_144 :
    m7bblo_00b_evBoxOk 6 ⟨489, 493, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_145 :
    m7bblo_00b_evBoxOk 6 ⟨493, 501, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_146 :
    m7bblo_00b_evBoxOk 6 ⟨501, 509, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_147 :
    m7bblo_00b_evBoxOk 6 ⟨509, 517, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_148 :
    m7bblo_00b_evBoxOk 6 ⟨517, 525, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_149 :
    m7bblo_00b_evBoxOk 6 ⟨525, 533, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_150 :
    m7bblo_00b_evBoxOk 6 ⟨533, 541, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_151 :
    m7bblo_00b_evBoxOk 6 ⟨541, 549, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_152 :
    m7bblo_00b_evBoxOk 6 ⟨549, 557, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_153 :
    m7bblo_00b_evBoxOk 6 ⟨557, 565, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_154 :
    m7bblo_00b_evBoxOk 6 ⟨565, 573, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_155 :
    m7bblo_00b_evBoxOk 6 ⟨573, 581, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_156 :
    m7bblo_00b_evBoxOk 6 ⟨581, 589, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_157 :
    m7bblo_00b_evBoxOk 6 ⟨589, 597, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_158 :
    m7bblo_00b_evBoxOk 6 ⟨597, 605, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_159 :
    m7bblo_00b_evBoxOk 6 ⟨605, 613, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_160 :
    m7bblo_00b_evBoxOk 6 ⟨613, 621, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_161 :
    m7bblo_00b_evBoxOk 6 ⟨621, 629, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_162 :
    m7bblo_00b_evBoxOk 6 ⟨629, 645, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_163 :
    m7bblo_00b_evBoxOk 6 ⟨645, 661, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_164 :
    m7bblo_00b_evBoxOk 6 ⟨661, 677, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_165 :
    m7bblo_00b_evBoxOk 6 ⟨677, 693, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_166 :
    m7bblo_00b_evBoxOk 6 ⟨693, 709, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_167 :
    m7bblo_00b_evBoxOk 6 ⟨709, 725, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_168 :
    m7bblo_00b_evBoxOk 6 ⟨725, 741, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_169 :
    m7bblo_00b_evBoxOk 6 ⟨741, 757, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_170 :
    m7bblo_00b_evBoxOk 6 ⟨757, 773, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_171 :
    m7bblo_00b_evBoxOk 6 ⟨773, 789, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_172 :
    m7bblo_00b_evBoxOk 6 ⟨789, 805, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_173 :
    m7bblo_00b_evBoxOk 6 ⟨805, 821, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_174 :
    m7bblo_00b_evBoxOk 6 ⟨821, 837, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_175 :
    m7bblo_00b_evBoxOk 6 ⟨837, 853, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_176 :
    m7bblo_00b_evBoxOk 6 ⟨853, 869, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_177 :
    m7bblo_00b_evBoxOk 6 ⟨869, 885, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_178 :
    m7bblo_00b_evBoxOk 6 ⟨885, 901, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_179 :
    m7bblo_00b_evBoxOk 6 ⟨901, 933, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_180 :
    m7bblo_00b_evBoxOk 6 ⟨933, 965, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_181 :
    m7bblo_00b_evBoxOk 6 ⟨965, 997, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_182 :
    m7bblo_00b_evBoxOk 6 ⟨997, 1029, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_183 :
    m7bblo_00b_evBoxOk 6 ⟨1029, 1061, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_184 :
    m7bblo_00b_evBoxOk 6 ⟨1061, 1093, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_185 :
    m7bblo_00b_evBoxOk 6 ⟨1093, 1125, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_186 :
    m7bblo_00b_evBoxOk 6 ⟨1125, 1157, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_187 :
    m7bblo_00b_evBoxOk 6 ⟨1157, 1189, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_188 :
    m7bblo_00b_evBoxOk 6 ⟨1189, 1221, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_189 :
    m7bblo_00b_evBoxOk 6 ⟨1221, 1253, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_190 :
    m7bblo_00b_evBoxOk 6 ⟨1253, 1285, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_191 :
    m7bblo_00b_evBoxOk 6 ⟨1285, 1317, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_192 :
    m7bblo_00b_evBoxOk 6 ⟨1317, 1349, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_193 :
    m7bblo_00b_evBoxOk 6 ⟨1349, 1381, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_194 :
    m7bblo_00b_evBoxOk 6 ⟨1381, 1413, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_195 :
    m7bblo_00b_evBoxOk 6 ⟨1413, 1445, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_196 :
    m7bblo_00b_evBoxOk 6 ⟨1445, 1477, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_197 :
    m7bblo_00b_evBoxOk 6 ⟨1477, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_00b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      309 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      7 1 (m7bblo_00b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_59 <|
  hr
private theorem m7bblo_00b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      397 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      309 32 (m7bblo_00b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_119 <|
  hr
private theorem m7bblo_00b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      933 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      397 32 (m7bblo_00b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_179 <|
  hr
private theorem m7bblo_00b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      933 32 m7bblo_00b_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_00b_ev6_197 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_00b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_00b_m11 m7bblo_00b_m12 m7bblo_00b_m22
      m7bblo_00b_m11Col m7bblo_00b_m12Col m7bblo_00b_m22Col
      m7bblo_00b_hsI m7bblo_00b_hσI m7bblo_00b_heI
      6 48 1
      7 1 m7bblo_00b_ev6_boxes = true :=
  m7bblo_00b_ev6_ok_s0 <|
  m7bblo_00b_ev6_ok_s1 <|
  m7bblo_00b_ev6_ok_s2 <|
  m7bblo_00b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
