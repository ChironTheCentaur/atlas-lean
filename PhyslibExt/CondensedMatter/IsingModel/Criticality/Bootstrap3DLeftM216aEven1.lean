/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5045, 0.5060] x [1.1650, 1.17125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm216a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216a_ev2_0 :
    lm216a_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_1 :
    lm216a_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_2 :
    lm216a_evBoxOk 2 ⟨99, 101, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_3 :
    lm216a_evBoxOk 2 ⟨101, 103, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_4 :
    lm216a_evBoxOk 2 ⟨103, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_5 :
    lm216a_evBoxOk 2 ⟨105, 107, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_6 :
    lm216a_evBoxOk 2 ⟨107, 109, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_7 :
    lm216a_evBoxOk 2 ⟨109, 111, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_8 :
    lm216a_evBoxOk 2 ⟨111, 113, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_9 :
    lm216a_evBoxOk 2 ⟨113, 115, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_10 :
    lm216a_evBoxOk 2 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_11 :
    lm216a_evBoxOk 2 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_12 :
    lm216a_evBoxOk 2 ⟨119, 121, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_13 :
    lm216a_evBoxOk 2 ⟨121, 123, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_14 :
    lm216a_evBoxOk 2 ⟨123, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_15 :
    lm216a_evBoxOk 2 ⟨125, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_16 :
    lm216a_evBoxOk 2 ⟨127, 129, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_17 :
    lm216a_evBoxOk 2 ⟨129, 131, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_18 :
    lm216a_evBoxOk 2 ⟨131, 133, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_19 :
    lm216a_evBoxOk 2 ⟨133, 135, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_20 :
    lm216a_evBoxOk 2 ⟨135, 137, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_21 :
    lm216a_evBoxOk 2 ⟨137, 139, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_22 :
    lm216a_evBoxOk 2 ⟨139, 141, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_23 :
    lm216a_evBoxOk 2 ⟨141, 143, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_24 :
    lm216a_evBoxOk 2 ⟨143, 145, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_25 :
    lm216a_evBoxOk 2 ⟨145, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_26 :
    lm216a_evBoxOk 2 ⟨147, 149, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_27 :
    lm216a_evBoxOk 2 ⟨149, 151, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_28 :
    lm216a_evBoxOk 2 ⟨151, 153, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_29 :
    lm216a_evBoxOk 2 ⟨153, 155, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_30 :
    lm216a_evBoxOk 2 ⟨155, 157, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_31 :
    lm216a_evBoxOk 2 ⟨157, 159, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_32 :
    lm216a_evBoxOk 2 ⟨159, 161, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_33 :
    lm216a_evBoxOk 2 ⟨161, 163, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_34 :
    lm216a_evBoxOk 2 ⟨163, 165, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_35 :
    lm216a_evBoxOk 2 ⟨165, 167, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_36 :
    lm216a_evBoxOk 2 ⟨167, 169, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_37 :
    lm216a_evBoxOk 2 ⟨169, 171, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_38 :
    lm216a_evBoxOk 2 ⟨171, 173, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_39 :
    lm216a_evBoxOk 2 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_40 :
    lm216a_evBoxOk 2 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_41 :
    lm216a_evBoxOk 2 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_42 :
    lm216a_evBoxOk 2 ⟨179, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_43 :
    lm216a_evBoxOk 2 ⟨181, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_44 :
    lm216a_evBoxOk 2 ⟨183, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_45 :
    lm216a_evBoxOk 2 ⟨185, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_46 :
    lm216a_evBoxOk 2 ⟨187, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_47 :
    lm216a_evBoxOk 2 ⟨189, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_48 :
    lm216a_evBoxOk 2 ⟨191, 193, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_49 :
    lm216a_evBoxOk 2 ⟨193, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_50 :
    lm216a_evBoxOk 2 ⟨195, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_51 :
    lm216a_evBoxOk 2 ⟨197, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_52 :
    lm216a_evBoxOk 2 ⟨199, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_53 :
    lm216a_evBoxOk 2 ⟨201, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_54 :
    lm216a_evBoxOk 2 ⟨203, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_55 :
    lm216a_evBoxOk 2 ⟨205, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_56 :
    lm216a_evBoxOk 2 ⟨207, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_57 :
    lm216a_evBoxOk 2 ⟨209, 211, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_58 :
    lm216a_evBoxOk 2 ⟨211, 213, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_59 :
    lm216a_evBoxOk 2 ⟨213, 215, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_60 :
    lm216a_evBoxOk 2 ⟨215, 217, 32, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_61 :
    lm216a_evBoxOk 2 ⟨217, 218, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_62 :
    lm216a_evBoxOk 2 ⟨218, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_63 :
    lm216a_evBoxOk 2 ⟨219, 220, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_64 :
    lm216a_evBoxOk 2 ⟨220, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_65 :
    lm216a_evBoxOk 2 ⟨221, 222, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_66 :
    lm216a_evBoxOk 2 ⟨222, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_67 :
    lm216a_evBoxOk 2 ⟨223, 224, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_68 :
    lm216a_evBoxOk 2 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_69 :
    lm216a_evBoxOk 2 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_70 :
    lm216a_evBoxOk 2 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_71 :
    lm216a_evBoxOk 2 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_72 :
    lm216a_evBoxOk 2 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_73 :
    lm216a_evBoxOk 2 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_74 :
    lm216a_evBoxOk 2 ⟨115, 116, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_75 :
    lm216a_evBoxOk 2 ⟨116, 117, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_76 :
    lm216a_evBoxOk 2 ⟨117, 118, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_77 :
    lm216a_evBoxOk 2 ⟨118, 119, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_78 :
    lm216a_evBoxOk 2 ⟨119, 120, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_79 :
    lm216a_evBoxOk 2 ⟨120, 121, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_80 :
    lm216a_evBoxOk 2 ⟨121, 122, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_81 :
    lm216a_evBoxOk 2 ⟨122, 123, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_82 :
    lm216a_evBoxOk 2 ⟨123, 124, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_83 :
    lm216a_evBoxOk 2 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_84 :
    lm216a_evBoxOk 2 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_85 :
    lm216a_evBoxOk 2 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_86 :
    lm216a_evBoxOk 2 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_87 :
    lm216a_evBoxOk 2 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_88 :
    lm216a_evBoxOk 2 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_89 :
    lm216a_evBoxOk 2 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_90 :
    lm216a_evBoxOk 2 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_91 :
    lm216a_evBoxOk 2 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_92 :
    lm216a_evBoxOk 2 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_93 :
    lm216a_evBoxOk 2 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_94 :
    lm216a_evBoxOk 2 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_95 :
    lm216a_evBoxOk 2 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_96 :
    lm216a_evBoxOk 2 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_97 :
    lm216a_evBoxOk 2 ⟨69, 70, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_98 :
    lm216a_evBoxOk 2 ⟨70, 71, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_99 :
    lm216a_evBoxOk 2 ⟨71, 72, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_100 :
    lm216a_evBoxOk 2 ⟨72, 73, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_101 :
    lm216a_evBoxOk 2 ⟨73, 74, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_102 :
    lm216a_evBoxOk 2 ⟨74, 75, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_103 :
    lm216a_evBoxOk 2 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_104 :
    lm216a_evBoxOk 2 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_105 :
    lm216a_evBoxOk 2 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_106 :
    lm216a_evBoxOk 2 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_107 :
    lm216a_evBoxOk 2 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_108 :
    lm216a_evBoxOk 2 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_109 :
    lm216a_evBoxOk 2 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_110 :
    lm216a_evBoxOk 2 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_111 :
    lm216a_evBoxOk 2 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_112 :
    lm216a_evBoxOk 2 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_113 :
    lm216a_evBoxOk 2 ⟨85, 87, 8, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_114 :
    lm216a_evBoxOk 2 ⟨87, 89, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_115 :
    lm216a_evBoxOk 2 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_116 :
    lm216a_evBoxOk 2 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_117 :
    lm216a_evBoxOk 2 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_118 :
    lm216a_evBoxOk 2 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_119 :
    lm216a_evBoxOk 2 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_120 :
    lm216a_evBoxOk 2 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_121 :
    lm216a_evBoxOk 2 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_122 :
    lm216a_evBoxOk 2 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_123 :
    lm216a_evBoxOk 2 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_124 :
    lm216a_evBoxOk 2 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_125 :
    lm216a_evBoxOk 2 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_126 :
    lm216a_evBoxOk 2 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_127 :
    lm216a_evBoxOk 2 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_128 :
    lm216a_evBoxOk 2 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_129 :
    lm216a_evBoxOk 2 ⟨117, 121, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_130 :
    lm216a_evBoxOk 2 ⟨121, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_131 :
    lm216a_evBoxOk 2 ⟨125, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_132 :
    lm216a_evBoxOk 2 ⟨129, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_133 :
    lm216a_evBoxOk 2 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_134 :
    lm216a_evBoxOk 2 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_135 :
    lm216a_evBoxOk 2 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_136 :
    lm216a_evBoxOk 2 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_137 :
    lm216a_evBoxOk 2 ⟨149, 153, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_138 :
    lm216a_evBoxOk 2 ⟨153, 157, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_139 :
    lm216a_evBoxOk 2 ⟨157, 161, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_140 :
    lm216a_evBoxOk 2 ⟨161, 165, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_141 :
    lm216a_evBoxOk 2 ⟨165, 169, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_142 :
    lm216a_evBoxOk 2 ⟨169, 173, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_143 :
    lm216a_evBoxOk 2 ⟨173, 177, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_144 :
    lm216a_evBoxOk 2 ⟨177, 181, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_145 :
    lm216a_evBoxOk 2 ⟨181, 185, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_146 :
    lm216a_evBoxOk 2 ⟨185, 193, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_147 :
    lm216a_evBoxOk 2 ⟨193, 201, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_148 :
    lm216a_evBoxOk 2 ⟨201, 209, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_149 :
    lm216a_evBoxOk 2 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_150 :
    lm216a_evBoxOk 2 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_151 :
    lm216a_evBoxOk 2 ⟨225, 233, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_152 :
    lm216a_evBoxOk 2 ⟨233, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_153 :
    lm216a_evBoxOk 2 ⟨241, 249, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_154 :
    lm216a_evBoxOk 2 ⟨249, 257, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_155 :
    lm216a_evBoxOk 2 ⟨257, 265, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_156 :
    lm216a_evBoxOk 2 ⟨265, 273, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_157 :
    lm216a_evBoxOk 2 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_158 :
    lm216a_evBoxOk 2 ⟨281, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_159 :
    lm216a_evBoxOk 2 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_160 :
    lm216a_evBoxOk 2 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_161 :
    lm216a_evBoxOk 2 ⟨305, 320, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      215 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      3 1 (lm216a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_59 <|
  hr
private theorem lm216a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      99 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      215 32 (lm216a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_119 <|
  hr
private theorem lm216a_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      99 8 lm216a_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev2_161 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm216a_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      2 40 1
      3 1 lm216a_ev2_boxes = true :=
  lm216a_ev2_ok_s0 <|
  lm216a_ev2_ok_s1 <|
  lm216a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
