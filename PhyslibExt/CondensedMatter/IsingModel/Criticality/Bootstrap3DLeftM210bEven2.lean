/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210bCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5045, 0.5060] x [1.09625, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm210b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210b_ev4_0 :
    lm210b_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_1 :
    lm210b_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_2 :
    lm210b_evBoxOk 4 ⟨323, 325, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_3 :
    lm210b_evBoxOk 4 ⟨325, 329, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_4 :
    lm210b_evBoxOk 4 ⟨329, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_5 :
    lm210b_evBoxOk 4 ⟨333, 337, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_6 :
    lm210b_evBoxOk 4 ⟨337, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_7 :
    lm210b_evBoxOk 4 ⟨339, 341, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_8 :
    lm210b_evBoxOk 4 ⟨341, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_9 :
    lm210b_evBoxOk 4 ⟨343, 345, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_10 :
    lm210b_evBoxOk 4 ⟨345, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_11 :
    lm210b_evBoxOk 4 ⟨347, 349, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_12 :
    lm210b_evBoxOk 4 ⟨349, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_13 :
    lm210b_evBoxOk 4 ⟨351, 353, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_14 :
    lm210b_evBoxOk 4 ⟨353, 355, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_15 :
    lm210b_evBoxOk 4 ⟨355, 357, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_16 :
    lm210b_evBoxOk 4 ⟨357, 359, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_17 :
    lm210b_evBoxOk 4 ⟨359, 360, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_18 :
    lm210b_evBoxOk 4 ⟨360, 361, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_19 :
    lm210b_evBoxOk 4 ⟨361, 362, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_20 :
    lm210b_evBoxOk 4 ⟨362, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_21 :
    lm210b_evBoxOk 4 ⟨363, 364, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_22 :
    lm210b_evBoxOk 4 ⟨364, 365, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_23 :
    lm210b_evBoxOk 4 ⟨365, 366, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_24 :
    lm210b_evBoxOk 4 ⟨366, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_25 :
    lm210b_evBoxOk 4 ⟨367, 368, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_26 :
    lm210b_evBoxOk 4 ⟨368, 369, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_27 :
    lm210b_evBoxOk 4 ⟨369, 370, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_28 :
    lm210b_evBoxOk 4 ⟨185, 186, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_29 :
    lm210b_evBoxOk 4 ⟨186, 187, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_30 :
    lm210b_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_31 :
    lm210b_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_32 :
    lm210b_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_33 :
    lm210b_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_34 :
    lm210b_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_35 :
    lm210b_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_36 :
    lm210b_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_37 :
    lm210b_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_38 :
    lm210b_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_39 :
    lm210b_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_40 :
    lm210b_evBoxOk 4 ⟨197, 198, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_41 :
    lm210b_evBoxOk 4 ⟨198, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_42 :
    lm210b_evBoxOk 4 ⟨199, 200, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_43 :
    lm210b_evBoxOk 4 ⟨100, 101, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_44 :
    lm210b_evBoxOk 4 ⟨101, 102, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_45 :
    lm210b_evBoxOk 4 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_46 :
    lm210b_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_47 :
    lm210b_evBoxOk 4 ⟨104, 105, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_48 :
    lm210b_evBoxOk 4 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_49 :
    lm210b_evBoxOk 4 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_50 :
    lm210b_evBoxOk 4 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_51 :
    lm210b_evBoxOk 4 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_52 :
    lm210b_evBoxOk 4 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_53 :
    lm210b_evBoxOk 4 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_54 :
    lm210b_evBoxOk 4 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_55 :
    lm210b_evBoxOk 4 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_56 :
    lm210b_evBoxOk 4 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_57 :
    lm210b_evBoxOk 4 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_58 :
    lm210b_evBoxOk 4 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_59 :
    lm210b_evBoxOk 4 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_60 :
    lm210b_evBoxOk 4 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_61 :
    lm210b_evBoxOk 4 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_62 :
    lm210b_evBoxOk 4 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_63 :
    lm210b_evBoxOk 4 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_64 :
    lm210b_evBoxOk 4 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_65 :
    lm210b_evBoxOk 4 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_66 :
    lm210b_evBoxOk 4 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_67 :
    lm210b_evBoxOk 4 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_68 :
    lm210b_evBoxOk 4 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_69 :
    lm210b_evBoxOk 4 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_70 :
    lm210b_evBoxOk 4 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_71 :
    lm210b_evBoxOk 4 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_72 :
    lm210b_evBoxOk 4 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_73 :
    lm210b_evBoxOk 4 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_74 :
    lm210b_evBoxOk 4 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_75 :
    lm210b_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_76 :
    lm210b_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_77 :
    lm210b_evBoxOk 4 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_78 :
    lm210b_evBoxOk 4 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_79 :
    lm210b_evBoxOk 4 ⟨68, 69, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_80 :
    lm210b_evBoxOk 4 ⟨69, 70, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_81 :
    lm210b_evBoxOk 4 ⟨70, 71, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_82 :
    lm210b_evBoxOk 4 ⟨71, 72, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_83 :
    lm210b_evBoxOk 4 ⟨72, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_84 :
    lm210b_evBoxOk 4 ⟨73, 74, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_85 :
    lm210b_evBoxOk 4 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_86 :
    lm210b_evBoxOk 4 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_87 :
    lm210b_evBoxOk 4 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_88 :
    lm210b_evBoxOk 4 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_89 :
    lm210b_evBoxOk 4 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_90 :
    lm210b_evBoxOk 4 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_91 :
    lm210b_evBoxOk 4 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_92 :
    lm210b_evBoxOk 4 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_93 :
    lm210b_evBoxOk 4 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_94 :
    lm210b_evBoxOk 4 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_95 :
    lm210b_evBoxOk 4 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_96 :
    lm210b_evBoxOk 4 ⟨85, 87, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_97 :
    lm210b_evBoxOk 4 ⟨87, 89, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_98 :
    lm210b_evBoxOk 4 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_99 :
    lm210b_evBoxOk 4 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_100 :
    lm210b_evBoxOk 4 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_101 :
    lm210b_evBoxOk 4 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_102 :
    lm210b_evBoxOk 4 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_103 :
    lm210b_evBoxOk 4 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_104 :
    lm210b_evBoxOk 4 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_105 :
    lm210b_evBoxOk 4 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_106 :
    lm210b_evBoxOk 4 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_107 :
    lm210b_evBoxOk 4 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_108 :
    lm210b_evBoxOk 4 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_109 :
    lm210b_evBoxOk 4 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_110 :
    lm210b_evBoxOk 4 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_111 :
    lm210b_evBoxOk 4 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_112 :
    lm210b_evBoxOk 4 ⟨117, 121, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_113 :
    lm210b_evBoxOk 4 ⟨121, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_114 :
    lm210b_evBoxOk 4 ⟨125, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_115 :
    lm210b_evBoxOk 4 ⟨129, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_116 :
    lm210b_evBoxOk 4 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_117 :
    lm210b_evBoxOk 4 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_118 :
    lm210b_evBoxOk 4 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_119 :
    lm210b_evBoxOk 4 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_120 :
    lm210b_evBoxOk 4 ⟨149, 153, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_121 :
    lm210b_evBoxOk 4 ⟨153, 157, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_122 :
    lm210b_evBoxOk 4 ⟨157, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_123 :
    lm210b_evBoxOk 4 ⟨161, 165, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_124 :
    lm210b_evBoxOk 4 ⟨165, 169, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_125 :
    lm210b_evBoxOk 4 ⟨169, 173, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_126 :
    lm210b_evBoxOk 4 ⟨173, 177, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_127 :
    lm210b_evBoxOk 4 ⟨177, 181, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_128 :
    lm210b_evBoxOk 4 ⟨181, 185, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_129 :
    lm210b_evBoxOk 4 ⟨185, 193, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_130 :
    lm210b_evBoxOk 4 ⟨193, 201, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_131 :
    lm210b_evBoxOk 4 ⟨201, 209, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_132 :
    lm210b_evBoxOk 4 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_133 :
    lm210b_evBoxOk 4 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_134 :
    lm210b_evBoxOk 4 ⟨225, 233, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_135 :
    lm210b_evBoxOk 4 ⟨233, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_136 :
    lm210b_evBoxOk 4 ⟨241, 249, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_137 :
    lm210b_evBoxOk 4 ⟨249, 257, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_138 :
    lm210b_evBoxOk 4 ⟨257, 265, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_139 :
    lm210b_evBoxOk 4 ⟨265, 273, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_140 :
    lm210b_evBoxOk 4 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_141 :
    lm210b_evBoxOk 4 ⟨281, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_142 :
    lm210b_evBoxOk 4 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_143 :
    lm210b_evBoxOk 4 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_144 :
    lm210b_evBoxOk 4 ⟨305, 320, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm210b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      117 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      5 1 (lm210b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_59 <|
  hr
private theorem lm210b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      149 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      117 16 (lm210b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_119 <|
  hr
private theorem lm210b_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      149 8 lm210b_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210b_ev4_144 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210b_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210b_m11 lm210b_m12 lm210b_m22
      lm210b_m11Col lm210b_m12Col lm210b_m22Col
      lm210b_hsI lm210b_hσI lm210b_heI
      4 40 1
      5 1 lm210b_ev4_boxes = true :=
  lm210b_ev4_ok_s0 <|
  lm210b_ev4_ok_s1 <|
  lm210b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
