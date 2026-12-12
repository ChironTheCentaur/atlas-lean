/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi01aCore

/-!
# Mixed Even Chunk 2 for `[0.506,0.5065]x[1.2625,1.26625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4hi_01a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_01a_ev4_0 :
    m4hi_01a_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_1 :
    m4hi_01a_evBoxOk 4 ⟨161, 162, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_2 :
    m4hi_01a_evBoxOk 4 ⟨81, 82, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_3 :
    m4hi_01a_evBoxOk 4 ⟨82, 83, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_4 :
    m4hi_01a_evBoxOk 4 ⟨83, 84, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_5 :
    m4hi_01a_evBoxOk 4 ⟨84, 85, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_6 :
    m4hi_01a_evBoxOk 4 ⟨85, 86, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_7 :
    m4hi_01a_evBoxOk 4 ⟨86, 87, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_8 :
    m4hi_01a_evBoxOk 4 ⟨87, 88, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_9 :
    m4hi_01a_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_10 :
    m4hi_01a_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_11 :
    m4hi_01a_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_12 :
    m4hi_01a_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_13 :
    m4hi_01a_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_14 :
    m4hi_01a_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_15 :
    m4hi_01a_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_16 :
    m4hi_01a_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_17 :
    m4hi_01a_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_18 :
    m4hi_01a_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_19 :
    m4hi_01a_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_20 :
    m4hi_01a_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_21 :
    m4hi_01a_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_22 :
    m4hi_01a_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_23 :
    m4hi_01a_evBoxOk 4 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_24 :
    m4hi_01a_evBoxOk 4 ⟨103, 104, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_25 :
    m4hi_01a_evBoxOk 4 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_26 :
    m4hi_01a_evBoxOk 4 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_27 :
    m4hi_01a_evBoxOk 4 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_28 :
    m4hi_01a_evBoxOk 4 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_29 :
    m4hi_01a_evBoxOk 4 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_30 :
    m4hi_01a_evBoxOk 4 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_31 :
    m4hi_01a_evBoxOk 4 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_32 :
    m4hi_01a_evBoxOk 4 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_33 :
    m4hi_01a_evBoxOk 4 ⟨112, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_34 :
    m4hi_01a_evBoxOk 4 ⟨113, 114, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_35 :
    m4hi_01a_evBoxOk 4 ⟨114, 115, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_36 :
    m4hi_01a_evBoxOk 4 ⟨115, 116, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_37 :
    m4hi_01a_evBoxOk 4 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_38 :
    m4hi_01a_evBoxOk 4 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_39 :
    m4hi_01a_evBoxOk 4 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_40 :
    m4hi_01a_evBoxOk 4 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_41 :
    m4hi_01a_evBoxOk 4 ⟨236, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_42 :
    m4hi_01a_evBoxOk 4 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_43 :
    m4hi_01a_evBoxOk 4 ⟨238, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_44 :
    m4hi_01a_evBoxOk 4 ⟨239, 240, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_45 :
    m4hi_01a_evBoxOk 4 ⟨240, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_46 :
    m4hi_01a_evBoxOk 4 ⟨241, 242, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_47 :
    m4hi_01a_evBoxOk 4 ⟨242, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_48 :
    m4hi_01a_evBoxOk 4 ⟨243, 244, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_49 :
    m4hi_01a_evBoxOk 4 ⟨244, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_50 :
    m4hi_01a_evBoxOk 4 ⟨245, 246, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_51 :
    m4hi_01a_evBoxOk 4 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_52 :
    m4hi_01a_evBoxOk 4 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_53 :
    m4hi_01a_evBoxOk 4 ⟨248, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_54 :
    m4hi_01a_evBoxOk 4 ⟨249, 250, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_55 :
    m4hi_01a_evBoxOk 4 ⟨250, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_56 :
    m4hi_01a_evBoxOk 4 ⟨251, 252, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_57 :
    m4hi_01a_evBoxOk 4 ⟨126, 127, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_58 :
    m4hi_01a_evBoxOk 4 ⟨127, 128, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_59 :
    m4hi_01a_evBoxOk 4 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_60 :
    m4hi_01a_evBoxOk 4 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_61 :
    m4hi_01a_evBoxOk 4 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_62 :
    m4hi_01a_evBoxOk 4 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_63 :
    m4hi_01a_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_64 :
    m4hi_01a_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_65 :
    m4hi_01a_evBoxOk 4 ⟨134, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_66 :
    m4hi_01a_evBoxOk 4 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_67 :
    m4hi_01a_evBoxOk 4 ⟨68, 69, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_68 :
    m4hi_01a_evBoxOk 4 ⟨69, 70, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_69 :
    m4hi_01a_evBoxOk 4 ⟨70, 71, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_70 :
    m4hi_01a_evBoxOk 4 ⟨71, 72, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_71 :
    m4hi_01a_evBoxOk 4 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_72 :
    m4hi_01a_evBoxOk 4 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_73 :
    m4hi_01a_evBoxOk 4 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_74 :
    m4hi_01a_evBoxOk 4 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_75 :
    m4hi_01a_evBoxOk 4 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_76 :
    m4hi_01a_evBoxOk 4 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_77 :
    m4hi_01a_evBoxOk 4 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_78 :
    m4hi_01a_evBoxOk 4 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_79 :
    m4hi_01a_evBoxOk 4 ⟨40, 41, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_80 :
    m4hi_01a_evBoxOk 4 ⟨41, 42, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_81 :
    m4hi_01a_evBoxOk 4 ⟨42, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_82 :
    m4hi_01a_evBoxOk 4 ⟨43, 44, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_83 :
    m4hi_01a_evBoxOk 4 ⟨44, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_84 :
    m4hi_01a_evBoxOk 4 ⟨45, 46, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_85 :
    m4hi_01a_evBoxOk 4 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_86 :
    m4hi_01a_evBoxOk 4 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_87 :
    m4hi_01a_evBoxOk 4 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_88 :
    m4hi_01a_evBoxOk 4 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_89 :
    m4hi_01a_evBoxOk 4 ⟨50, 51, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_90 :
    m4hi_01a_evBoxOk 4 ⟨51, 52, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_91 :
    m4hi_01a_evBoxOk 4 ⟨52, 53, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_92 :
    m4hi_01a_evBoxOk 4 ⟨53, 54, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_93 :
    m4hi_01a_evBoxOk 4 ⟨27, 28, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_94 :
    m4hi_01a_evBoxOk 4 ⟨28, 29, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_95 :
    m4hi_01a_evBoxOk 4 ⟨29, 30, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_96 :
    m4hi_01a_evBoxOk 4 ⟨30, 31, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_97 :
    m4hi_01a_evBoxOk 4 ⟨31, 32, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_98 :
    m4hi_01a_evBoxOk 4 ⟨32, 33, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_99 :
    m4hi_01a_evBoxOk 4 ⟨33, 34, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_100 :
    m4hi_01a_evBoxOk 4 ⟨34, 35, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_101 :
    m4hi_01a_evBoxOk 4 ⟨35, 36, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_102 :
    m4hi_01a_evBoxOk 4 ⟨36, 37, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_103 :
    m4hi_01a_evBoxOk 4 ⟨37, 38, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_104 :
    m4hi_01a_evBoxOk 4 ⟨38, 39, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_105 :
    m4hi_01a_evBoxOk 4 ⟨39, 40, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_106 :
    m4hi_01a_evBoxOk 4 ⟨40, 41, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_107 :
    m4hi_01a_evBoxOk 4 ⟨41, 42, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_108 :
    m4hi_01a_evBoxOk 4 ⟨21, 22, 1, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_109 :
    m4hi_01a_evBoxOk 4 ⟨22, 23, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_110 :
    m4hi_01a_evBoxOk 4 ⟨23, 24, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_111 :
    m4hi_01a_evBoxOk 4 ⟨24, 25, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_112 :
    m4hi_01a_evBoxOk 4 ⟨25, 26, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_113 :
    m4hi_01a_evBoxOk 4 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_114 :
    m4hi_01a_evBoxOk 4 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_115 :
    m4hi_01a_evBoxOk 4 ⟨28, 29, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_116 :
    m4hi_01a_evBoxOk 4 ⟨29, 30, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_117 :
    m4hi_01a_evBoxOk 4 ⟨30, 31, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_118 :
    m4hi_01a_evBoxOk 4 ⟨31, 32, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_119 :
    m4hi_01a_evBoxOk 4 ⟨32, 33, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_120 :
    m4hi_01a_evBoxOk 4 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_121 :
    m4hi_01a_evBoxOk 4 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_122 :
    m4hi_01a_evBoxOk 4 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_123 :
    m4hi_01a_evBoxOk 4 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_124 :
    m4hi_01a_evBoxOk 4 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_125 :
    m4hi_01a_evBoxOk 4 ⟨38, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_01a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      129 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      5 1 (m4hi_01a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_59 <|
  hr
private theorem m4hi_01a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      33 1 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      129 16 (m4hi_01a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_119 <|
  hr
private theorem m4hi_01a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      33 1 m4hi_01a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_01a_ev4_125 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_01a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_01a_m11 m4hi_01a_m12 m4hi_01a_m22
      m4hi_01a_m11Col m4hi_01a_m12Col m4hi_01a_m22Col
      m4hi_01a_hsI m4hi_01a_hσI m4hi_01a_heI
      4 40 1
      5 1 m4hi_01a_ev4_boxes = true :=
  m4hi_01a_ev4_ok_s0 <|
  m4hi_01a_ev4_ok_s1 <|
  m4hi_01a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
