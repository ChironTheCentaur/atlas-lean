/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A11bCore

/-!
# Mixed Even Chunk 4 for `[0.515,0.516]x[1.2575,1.26]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m8a_11b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_11b_ev8_0 :
    m8a_11b_evBoxOk 8 ⟨144, 145, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_1 :
    m8a_11b_evBoxOk 8 ⟨145, 146, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_2 :
    m8a_11b_evBoxOk 8 ⟨146, 147, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_3 :
    m8a_11b_evBoxOk 8 ⟨147, 148, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_4 :
    m8a_11b_evBoxOk 8 ⟨148, 149, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_5 :
    m8a_11b_evBoxOk 8 ⟨149, 150, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_6 :
    m8a_11b_evBoxOk 8 ⟨150, 151, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_7 :
    m8a_11b_evBoxOk 8 ⟨151, 152, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_8 :
    m8a_11b_evBoxOk 8 ⟨152, 153, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_9 :
    m8a_11b_evBoxOk 8 ⟨153, 154, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_10 :
    m8a_11b_evBoxOk 8 ⟨154, 155, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_11 :
    m8a_11b_evBoxOk 8 ⟨155, 156, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_12 :
    m8a_11b_evBoxOk 8 ⟨156, 157, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_13 :
    m8a_11b_evBoxOk 8 ⟨157, 158, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_14 :
    m8a_11b_evBoxOk 8 ⟨158, 159, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_15 :
    m8a_11b_evBoxOk 8 ⟨159, 160, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_16 :
    m8a_11b_evBoxOk 8 ⟨160, 161, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_17 :
    m8a_11b_evBoxOk 8 ⟨161, 162, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_18 :
    m8a_11b_evBoxOk 8 ⟨324, 325, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_19 :
    m8a_11b_evBoxOk 8 ⟨325, 326, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_20 :
    m8a_11b_evBoxOk 8 ⟨326, 327, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_21 :
    m8a_11b_evBoxOk 8 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_22 :
    m8a_11b_evBoxOk 8 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_23 :
    m8a_11b_evBoxOk 8 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_24 :
    m8a_11b_evBoxOk 8 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_25 :
    m8a_11b_evBoxOk 8 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_26 :
    m8a_11b_evBoxOk 8 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_27 :
    m8a_11b_evBoxOk 8 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_28 :
    m8a_11b_evBoxOk 8 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_29 :
    m8a_11b_evBoxOk 8 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_30 :
    m8a_11b_evBoxOk 8 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_31 :
    m8a_11b_evBoxOk 8 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_32 :
    m8a_11b_evBoxOk 8 ⟨338, 339, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_33 :
    m8a_11b_evBoxOk 8 ⟨339, 340, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_34 :
    m8a_11b_evBoxOk 8 ⟨340, 341, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_35 :
    m8a_11b_evBoxOk 8 ⟨341, 342, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_36 :
    m8a_11b_evBoxOk 8 ⟨171, 172, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_37 :
    m8a_11b_evBoxOk 8 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_38 :
    m8a_11b_evBoxOk 8 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_39 :
    m8a_11b_evBoxOk 8 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_40 :
    m8a_11b_evBoxOk 8 ⟨175, 176, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_41 :
    m8a_11b_evBoxOk 8 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_42 :
    m8a_11b_evBoxOk 8 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_43 :
    m8a_11b_evBoxOk 8 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_44 :
    m8a_11b_evBoxOk 8 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_45 :
    m8a_11b_evBoxOk 8 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_46 :
    m8a_11b_evBoxOk 8 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_47 :
    m8a_11b_evBoxOk 8 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_48 :
    m8a_11b_evBoxOk 8 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_49 :
    m8a_11b_evBoxOk 8 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_50 :
    m8a_11b_evBoxOk 8 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_51 :
    m8a_11b_evBoxOk 8 ⟨93, 94, 8, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_52 :
    m8a_11b_evBoxOk 8 ⟨94, 95, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_53 :
    m8a_11b_evBoxOk 8 ⟨95, 96, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_54 :
    m8a_11b_evBoxOk 8 ⟨96, 97, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_55 :
    m8a_11b_evBoxOk 8 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_56 :
    m8a_11b_evBoxOk 8 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_57 :
    m8a_11b_evBoxOk 8 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_58 :
    m8a_11b_evBoxOk 8 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_59 :
    m8a_11b_evBoxOk 8 ⟨101, 102, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_60 :
    m8a_11b_evBoxOk 8 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_61 :
    m8a_11b_evBoxOk 8 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_62 :
    m8a_11b_evBoxOk 8 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_63 :
    m8a_11b_evBoxOk 8 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_64 :
    m8a_11b_evBoxOk 8 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_65 :
    m8a_11b_evBoxOk 8 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_66 :
    m8a_11b_evBoxOk 8 ⟨108, 109, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_67 :
    m8a_11b_evBoxOk 8 ⟨109, 110, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_68 :
    m8a_11b_evBoxOk 8 ⟨110, 111, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_69 :
    m8a_11b_evBoxOk 8 ⟨111, 112, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_70 :
    m8a_11b_evBoxOk 8 ⟨112, 113, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_71 :
    m8a_11b_evBoxOk 8 ⟨113, 114, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_72 :
    m8a_11b_evBoxOk 8 ⟨57, 58, 4, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_73 :
    m8a_11b_evBoxOk 8 ⟨58, 59, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_74 :
    m8a_11b_evBoxOk 8 ⟨59, 60, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_75 :
    m8a_11b_evBoxOk 8 ⟨60, 61, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_76 :
    m8a_11b_evBoxOk 8 ⟨61, 62, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_77 :
    m8a_11b_evBoxOk 8 ⟨62, 63, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_78 :
    m8a_11b_evBoxOk 8 ⟨63, 64, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_79 :
    m8a_11b_evBoxOk 8 ⟨64, 65, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_80 :
    m8a_11b_evBoxOk 8 ⟨65, 66, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_81 :
    m8a_11b_evBoxOk 8 ⟨66, 67, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_82 :
    m8a_11b_evBoxOk 8 ⟨67, 68, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_83 :
    m8a_11b_evBoxOk 8 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_84 :
    m8a_11b_evBoxOk 8 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_85 :
    m8a_11b_evBoxOk 8 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_86 :
    m8a_11b_evBoxOk 8 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_87 :
    m8a_11b_evBoxOk 8 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_88 :
    m8a_11b_evBoxOk 8 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_89 :
    m8a_11b_evBoxOk 8 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_90 :
    m8a_11b_evBoxOk 8 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_91 :
    m8a_11b_evBoxOk 8 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_92 :
    m8a_11b_evBoxOk 8 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_93 :
    m8a_11b_evBoxOk 8 ⟨39, 40, 2, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_94 :
    m8a_11b_evBoxOk 8 ⟨40, 41, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_95 :
    m8a_11b_evBoxOk 8 ⟨41, 42, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_96 :
    m8a_11b_evBoxOk 8 ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_97 :
    m8a_11b_evBoxOk 8 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_98 :
    m8a_11b_evBoxOk 8 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_99 :
    m8a_11b_evBoxOk 8 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_100 :
    m8a_11b_evBoxOk 8 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_101 :
    m8a_11b_evBoxOk 8 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_102 :
    m8a_11b_evBoxOk 8 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_103 :
    m8a_11b_evBoxOk 8 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_104 :
    m8a_11b_evBoxOk 8 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_105 :
    m8a_11b_evBoxOk 8 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_106 :
    m8a_11b_evBoxOk 8 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_107 :
    m8a_11b_evBoxOk 8 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_108 :
    m8a_11b_evBoxOk 8 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_109 :
    m8a_11b_evBoxOk 8 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_110 :
    m8a_11b_evBoxOk 8 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_111 :
    m8a_11b_evBoxOk 8 ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_112 :
    m8a_11b_evBoxOk 8 ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_113 :
    m8a_11b_evBoxOk 8 ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_114 :
    m8a_11b_evBoxOk 8 ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_115 :
    m8a_11b_evBoxOk 8 ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_116 :
    m8a_11b_evBoxOk 8 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_117 :
    m8a_11b_evBoxOk 8 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_118 :
    m8a_11b_evBoxOk 8 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_119 :
    m8a_11b_evBoxOk 8 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_120 :
    m8a_11b_evBoxOk 8 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_121 :
    m8a_11b_evBoxOk 8 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_122 :
    m8a_11b_evBoxOk 8 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_123 :
    m8a_11b_evBoxOk 8 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_124 :
    m8a_11b_evBoxOk 8 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_125 :
    m8a_11b_evBoxOk 8 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_126 :
    m8a_11b_evBoxOk 8 ⟨87, 89, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_127 :
    m8a_11b_evBoxOk 8 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_128 :
    m8a_11b_evBoxOk 8 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_129 :
    m8a_11b_evBoxOk 8 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_11b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      102 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      9 1 (m8a_11b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_59 <|
  hr
private theorem m8a_11b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      75 2 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      102 8 (m8a_11b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_119 <|
  hr
private theorem m8a_11b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      75 2 m8a_11b_ev8_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11b_ev8_129 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_11b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11b_m11 m8a_11b_m12 m8a_11b_m22
      m8a_11b_m11Col m8a_11b_m12Col m8a_11b_m22Col
      m8a_11b_hsI m8a_11b_hσI m8a_11b_heI
      8 48 1
      9 1 m8a_11b_ev8_boxes = true :=
  m8a_11b_ev8_ok_s0 <|
  m8a_11b_ev8_ok_s1 <|
  m8a_11b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
