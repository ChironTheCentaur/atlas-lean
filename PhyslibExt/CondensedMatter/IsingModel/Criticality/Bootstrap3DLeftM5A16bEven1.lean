/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A16bCore

/-!
# Mixed Even Chunk 1 for `[0.5105,0.512]x[1.225,1.23]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m5a_16b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_16b_ev2_0 :
    m5a_16b_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_1 :
    m5a_16b_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_2 :
    m5a_16b_evBoxOk 2 ⟨99, 101, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_3 :
    m5a_16b_evBoxOk 2 ⟨101, 103, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_4 :
    m5a_16b_evBoxOk 2 ⟨103, 104, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_5 :
    m5a_16b_evBoxOk 2 ⟨104, 105, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_6 :
    m5a_16b_evBoxOk 2 ⟨105, 106, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_7 :
    m5a_16b_evBoxOk 2 ⟨106, 107, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_8 :
    m5a_16b_evBoxOk 2 ⟨107, 108, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_9 :
    m5a_16b_evBoxOk 2 ⟨108, 109, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_10 :
    m5a_16b_evBoxOk 2 ⟨109, 110, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_11 :
    m5a_16b_evBoxOk 2 ⟨110, 111, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_12 :
    m5a_16b_evBoxOk 2 ⟨111, 112, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_13 :
    m5a_16b_evBoxOk 2 ⟨56, 57, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_14 :
    m5a_16b_evBoxOk 2 ⟨57, 58, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_15 :
    m5a_16b_evBoxOk 2 ⟨58, 59, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_16 :
    m5a_16b_evBoxOk 2 ⟨59, 60, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_17 :
    m5a_16b_evBoxOk 2 ⟨60, 61, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_18 :
    m5a_16b_evBoxOk 2 ⟨61, 62, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_19 :
    m5a_16b_evBoxOk 2 ⟨62, 63, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_20 :
    m5a_16b_evBoxOk 2 ⟨63, 64, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_21 :
    m5a_16b_evBoxOk 2 ⟨64, 65, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_22 :
    m5a_16b_evBoxOk 2 ⟨65, 66, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_23 :
    m5a_16b_evBoxOk 2 ⟨66, 67, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_24 :
    m5a_16b_evBoxOk 2 ⟨67, 68, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_25 :
    m5a_16b_evBoxOk 2 ⟨68, 69, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_26 :
    m5a_16b_evBoxOk 2 ⟨69, 70, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_27 :
    m5a_16b_evBoxOk 2 ⟨70, 71, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_28 :
    m5a_16b_evBoxOk 2 ⟨71, 72, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_29 :
    m5a_16b_evBoxOk 2 ⟨72, 73, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_30 :
    m5a_16b_evBoxOk 2 ⟨146, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_31 :
    m5a_16b_evBoxOk 2 ⟨147, 148, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_32 :
    m5a_16b_evBoxOk 2 ⟨148, 149, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_33 :
    m5a_16b_evBoxOk 2 ⟨149, 150, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_34 :
    m5a_16b_evBoxOk 2 ⟨150, 151, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_35 :
    m5a_16b_evBoxOk 2 ⟨151, 152, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_36 :
    m5a_16b_evBoxOk 2 ⟨152, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_37 :
    m5a_16b_evBoxOk 2 ⟨153, 154, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_38 :
    m5a_16b_evBoxOk 2 ⟨77, 78, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_39 :
    m5a_16b_evBoxOk 2 ⟨78, 79, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_40 :
    m5a_16b_evBoxOk 2 ⟨79, 80, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_41 :
    m5a_16b_evBoxOk 2 ⟨80, 81, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_42 :
    m5a_16b_evBoxOk 2 ⟨81, 82, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_43 :
    m5a_16b_evBoxOk 2 ⟨82, 83, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_44 :
    m5a_16b_evBoxOk 2 ⟨83, 84, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_45 :
    m5a_16b_evBoxOk 2 ⟨84, 85, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_46 :
    m5a_16b_evBoxOk 2 ⟨85, 86, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_47 :
    m5a_16b_evBoxOk 2 ⟨86, 87, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_48 :
    m5a_16b_evBoxOk 2 ⟨87, 88, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_49 :
    m5a_16b_evBoxOk 2 ⟨88, 89, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_50 :
    m5a_16b_evBoxOk 2 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_51 :
    m5a_16b_evBoxOk 2 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_52 :
    m5a_16b_evBoxOk 2 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_53 :
    m5a_16b_evBoxOk 2 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_54 :
    m5a_16b_evBoxOk 2 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_55 :
    m5a_16b_evBoxOk 2 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_56 :
    m5a_16b_evBoxOk 2 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_57 :
    m5a_16b_evBoxOk 2 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_58 :
    m5a_16b_evBoxOk 2 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_59 :
    m5a_16b_evBoxOk 2 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_60 :
    m5a_16b_evBoxOk 2 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_61 :
    m5a_16b_evBoxOk 2 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_62 :
    m5a_16b_evBoxOk 2 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_63 :
    m5a_16b_evBoxOk 2 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_64 :
    m5a_16b_evBoxOk 2 ⟨103, 104, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_65 :
    m5a_16b_evBoxOk 2 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_66 :
    m5a_16b_evBoxOk 2 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_67 :
    m5a_16b_evBoxOk 2 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_68 :
    m5a_16b_evBoxOk 2 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_69 :
    m5a_16b_evBoxOk 2 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_70 :
    m5a_16b_evBoxOk 2 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_71 :
    m5a_16b_evBoxOk 2 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_72 :
    m5a_16b_evBoxOk 2 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_73 :
    m5a_16b_evBoxOk 2 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_74 :
    m5a_16b_evBoxOk 2 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_75 :
    m5a_16b_evBoxOk 2 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_76 :
    m5a_16b_evBoxOk 2 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_77 :
    m5a_16b_evBoxOk 2 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_78 :
    m5a_16b_evBoxOk 2 ⟨117, 118, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_79 :
    m5a_16b_evBoxOk 2 ⟨118, 119, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_80 :
    m5a_16b_evBoxOk 2 ⟨119, 120, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_81 :
    m5a_16b_evBoxOk 2 ⟨120, 121, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_82 :
    m5a_16b_evBoxOk 2 ⟨121, 122, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_83 :
    m5a_16b_evBoxOk 2 ⟨122, 123, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_84 :
    m5a_16b_evBoxOk 2 ⟨123, 124, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_85 :
    m5a_16b_evBoxOk 2 ⟨124, 125, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_86 :
    m5a_16b_evBoxOk 2 ⟨125, 126, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_87 :
    m5a_16b_evBoxOk 2 ⟨126, 127, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_88 :
    m5a_16b_evBoxOk 2 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_89 :
    m5a_16b_evBoxOk 2 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_90 :
    m5a_16b_evBoxOk 2 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_91 :
    m5a_16b_evBoxOk 2 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_92 :
    m5a_16b_evBoxOk 2 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_93 :
    m5a_16b_evBoxOk 2 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_94 :
    m5a_16b_evBoxOk 2 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_95 :
    m5a_16b_evBoxOk 2 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_96 :
    m5a_16b_evBoxOk 2 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_97 :
    m5a_16b_evBoxOk 2 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_98 :
    m5a_16b_evBoxOk 2 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_99 :
    m5a_16b_evBoxOk 2 ⟨138, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_100 :
    m5a_16b_evBoxOk 2 ⟨139, 141, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_101 :
    m5a_16b_evBoxOk 2 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_102 :
    m5a_16b_evBoxOk 2 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_103 :
    m5a_16b_evBoxOk 2 ⟨145, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_104 :
    m5a_16b_evBoxOk 2 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_105 :
    m5a_16b_evBoxOk 2 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_106 :
    m5a_16b_evBoxOk 2 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_107 :
    m5a_16b_evBoxOk 2 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_108 :
    m5a_16b_evBoxOk 2 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_109 :
    m5a_16b_evBoxOk 2 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_110 :
    m5a_16b_evBoxOk 2 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_111 :
    m5a_16b_evBoxOk 2 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_112 :
    m5a_16b_evBoxOk 2 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_113 :
    m5a_16b_evBoxOk 2 ⟨165, 169, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_114 :
    m5a_16b_evBoxOk 2 ⟨169, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_115 :
    m5a_16b_evBoxOk 2 ⟨173, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_116 :
    m5a_16b_evBoxOk 2 ⟨177, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_117 :
    m5a_16b_evBoxOk 2 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_118 :
    m5a_16b_evBoxOk 2 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_119 :
    m5a_16b_evBoxOk 2 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_120 :
    m5a_16b_evBoxOk 2 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_121 :
    m5a_16b_evBoxOk 2 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_122 :
    m5a_16b_evBoxOk 2 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_123 :
    m5a_16b_evBoxOk 2 ⟨205, 209, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_124 :
    m5a_16b_evBoxOk 2 ⟨209, 213, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_125 :
    m5a_16b_evBoxOk 2 ⟨213, 217, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_126 :
    m5a_16b_evBoxOk 2 ⟨217, 225, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_127 :
    m5a_16b_evBoxOk 2 ⟨225, 233, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_128 :
    m5a_16b_evBoxOk 2 ⟨233, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_129 :
    m5a_16b_evBoxOk 2 ⟨241, 249, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_130 :
    m5a_16b_evBoxOk 2 ⟨249, 257, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_131 :
    m5a_16b_evBoxOk 2 ⟨257, 265, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_132 :
    m5a_16b_evBoxOk 2 ⟨265, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_133 :
    m5a_16b_evBoxOk 2 ⟨273, 281, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_134 :
    m5a_16b_evBoxOk 2 ⟨281, 289, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_135 :
    m5a_16b_evBoxOk 2 ⟨289, 297, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_136 :
    m5a_16b_evBoxOk 2 ⟨297, 305, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_137 :
    m5a_16b_evBoxOk 2 ⟨305, 313, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_138 :
    m5a_16b_evBoxOk 2 ⟨313, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_139 :
    m5a_16b_evBoxOk 2 ⟨321, 329, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_140 :
    m5a_16b_evBoxOk 2 ⟨329, 337, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_141 :
    m5a_16b_evBoxOk 2 ⟨337, 353, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_142 :
    m5a_16b_evBoxOk 2 ⟨353, 369, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_143 :
    m5a_16b_evBoxOk 2 ⟨369, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_144 :
    m5a_16b_evBoxOk 2 ⟨385, 401, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_145 :
    m5a_16b_evBoxOk 2 ⟨401, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_146 :
    m5a_16b_evBoxOk 2 ⟨417, 433, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_147 :
    m5a_16b_evBoxOk 2 ⟨433, 449, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_148 :
    m5a_16b_evBoxOk 2 ⟨449, 465, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_149 :
    m5a_16b_evBoxOk 2 ⟨465, 481, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_150 :
    m5a_16b_evBoxOk 2 ⟨481, 497, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_151 :
    m5a_16b_evBoxOk 2 ⟨497, 513, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_152 :
    m5a_16b_evBoxOk 2 ⟨513, 529, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_153 :
    m5a_16b_evBoxOk 2 ⟨529, 545, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_154 :
    m5a_16b_evBoxOk 2 ⟨545, 561, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_155 :
    m5a_16b_evBoxOk 2 ⟨561, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_156 :
    m5a_16b_evBoxOk 2 ⟨577, 593, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_157 :
    m5a_16b_evBoxOk 2 ⟨593, 609, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_158 :
    m5a_16b_evBoxOk 2 ⟨609, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_16b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      99 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      3 1 (m5a_16b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_59 <|
  hr
private theorem m5a_16b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      193 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      99 16 (m5a_16b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_119 <|
  hr
private theorem m5a_16b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      193 16 m5a_16b_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_16b_ev2_158 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_16b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_16b_m11 m5a_16b_m12 m5a_16b_m22
      m5a_16b_m11Col m5a_16b_m12Col m5a_16b_m22Col
      m5a_16b_hsI m5a_16b_hσI m5a_16b_heI
      2 40 1
      3 1 m5a_16b_ev2_boxes = true :=
  m5a_16b_ev2_ok_s0 <|
  m5a_16b_ev2_ok_s1 <|
  m5a_16b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
