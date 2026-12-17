/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi00Core

/-!
# Mixed Even Chunk 1 for `[0.506,0.5065]x[1.255,1.2625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4hi_00` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_00_ev2_0 :
    m4hi_00_evBoxOk 2 ⟨96, 97, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_1 :
    m4hi_00_evBoxOk 2 ⟨97, 98, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_2 :
    m4hi_00_evBoxOk 2 ⟨98, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_3 :
    m4hi_00_evBoxOk 2 ⟨99, 100, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_4 :
    m4hi_00_evBoxOk 2 ⟨100, 101, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_5 :
    m4hi_00_evBoxOk 2 ⟨101, 103, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_6 :
    m4hi_00_evBoxOk 2 ⟨103, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_7 :
    m4hi_00_evBoxOk 2 ⟨105, 107, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_8 :
    m4hi_00_evBoxOk 2 ⟨107, 109, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_9 :
    m4hi_00_evBoxOk 2 ⟨109, 111, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_10 :
    m4hi_00_evBoxOk 2 ⟨111, 113, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_11 :
    m4hi_00_evBoxOk 2 ⟨113, 115, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_12 :
    m4hi_00_evBoxOk 2 ⟨115, 117, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_13 :
    m4hi_00_evBoxOk 2 ⟨117, 119, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_14 :
    m4hi_00_evBoxOk 2 ⟨119, 121, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_15 :
    m4hi_00_evBoxOk 2 ⟨121, 123, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_16 :
    m4hi_00_evBoxOk 2 ⟨123, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_17 :
    m4hi_00_evBoxOk 2 ⟨125, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_18 :
    m4hi_00_evBoxOk 2 ⟨127, 129, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_19 :
    m4hi_00_evBoxOk 2 ⟨129, 131, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_20 :
    m4hi_00_evBoxOk 2 ⟨131, 133, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_21 :
    m4hi_00_evBoxOk 2 ⟨133, 134, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_22 :
    m4hi_00_evBoxOk 2 ⟨134, 135, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_23 :
    m4hi_00_evBoxOk 2 ⟨135, 136, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_24 :
    m4hi_00_evBoxOk 2 ⟨136, 137, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_25 :
    m4hi_00_evBoxOk 2 ⟨137, 138, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_26 :
    m4hi_00_evBoxOk 2 ⟨138, 139, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_27 :
    m4hi_00_evBoxOk 2 ⟨139, 140, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_28 :
    m4hi_00_evBoxOk 2 ⟨140, 141, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_29 :
    m4hi_00_evBoxOk 2 ⟨141, 142, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_30 :
    m4hi_00_evBoxOk 2 ⟨142, 143, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_31 :
    m4hi_00_evBoxOk 2 ⟨143, 144, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_32 :
    m4hi_00_evBoxOk 2 ⟨144, 145, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_33 :
    m4hi_00_evBoxOk 2 ⟨145, 146, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_34 :
    m4hi_00_evBoxOk 2 ⟨146, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_35 :
    m4hi_00_evBoxOk 2 ⟨147, 148, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_36 :
    m4hi_00_evBoxOk 2 ⟨148, 149, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_37 :
    m4hi_00_evBoxOk 2 ⟨149, 150, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_38 :
    m4hi_00_evBoxOk 2 ⟨150, 151, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_39 :
    m4hi_00_evBoxOk 2 ⟨151, 152, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_40 :
    m4hi_00_evBoxOk 2 ⟨152, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_41 :
    m4hi_00_evBoxOk 2 ⟨153, 154, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_42 :
    m4hi_00_evBoxOk 2 ⟨154, 155, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_43 :
    m4hi_00_evBoxOk 2 ⟨155, 156, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_44 :
    m4hi_00_evBoxOk 2 ⟨78, 79, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_45 :
    m4hi_00_evBoxOk 2 ⟨79, 80, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_46 :
    m4hi_00_evBoxOk 2 ⟨80, 81, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_47 :
    m4hi_00_evBoxOk 2 ⟨81, 82, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_48 :
    m4hi_00_evBoxOk 2 ⟨82, 83, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_49 :
    m4hi_00_evBoxOk 2 ⟨83, 84, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_50 :
    m4hi_00_evBoxOk 2 ⟨84, 85, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_51 :
    m4hi_00_evBoxOk 2 ⟨85, 86, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_52 :
    m4hi_00_evBoxOk 2 ⟨86, 87, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_53 :
    m4hi_00_evBoxOk 2 ⟨87, 88, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_54 :
    m4hi_00_evBoxOk 2 ⟨88, 89, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_55 :
    m4hi_00_evBoxOk 2 ⟨89, 90, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_56 :
    m4hi_00_evBoxOk 2 ⟨90, 91, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_57 :
    m4hi_00_evBoxOk 2 ⟨91, 92, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_58 :
    m4hi_00_evBoxOk 2 ⟨92, 93, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_59 :
    m4hi_00_evBoxOk 2 ⟨93, 94, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_60 :
    m4hi_00_evBoxOk 2 ⟨94, 95, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_61 :
    m4hi_00_evBoxOk 2 ⟨95, 96, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_62 :
    m4hi_00_evBoxOk 2 ⟨96, 97, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_63 :
    m4hi_00_evBoxOk 2 ⟨97, 98, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_64 :
    m4hi_00_evBoxOk 2 ⟨98, 99, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_65 :
    m4hi_00_evBoxOk 2 ⟨99, 100, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_66 :
    m4hi_00_evBoxOk 2 ⟨100, 101, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_67 :
    m4hi_00_evBoxOk 2 ⟨101, 102, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_68 :
    m4hi_00_evBoxOk 2 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_69 :
    m4hi_00_evBoxOk 2 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_70 :
    m4hi_00_evBoxOk 2 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_71 :
    m4hi_00_evBoxOk 2 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_72 :
    m4hi_00_evBoxOk 2 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_73 :
    m4hi_00_evBoxOk 2 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_74 :
    m4hi_00_evBoxOk 2 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_75 :
    m4hi_00_evBoxOk 2 ⟨109, 110, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_76 :
    m4hi_00_evBoxOk 2 ⟨110, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_77 :
    m4hi_00_evBoxOk 2 ⟨111, 112, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_78 :
    m4hi_00_evBoxOk 2 ⟨112, 113, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_79 :
    m4hi_00_evBoxOk 2 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_80 :
    m4hi_00_evBoxOk 2 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_81 :
    m4hi_00_evBoxOk 2 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_82 :
    m4hi_00_evBoxOk 2 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_83 :
    m4hi_00_evBoxOk 2 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_84 :
    m4hi_00_evBoxOk 2 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_85 :
    m4hi_00_evBoxOk 2 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_86 :
    m4hi_00_evBoxOk 2 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_87 :
    m4hi_00_evBoxOk 2 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_88 :
    m4hi_00_evBoxOk 2 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_89 :
    m4hi_00_evBoxOk 2 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_90 :
    m4hi_00_evBoxOk 2 ⟨62, 63, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_91 :
    m4hi_00_evBoxOk 2 ⟨63, 64, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_92 :
    m4hi_00_evBoxOk 2 ⟨64, 65, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_93 :
    m4hi_00_evBoxOk 2 ⟨65, 66, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_94 :
    m4hi_00_evBoxOk 2 ⟨66, 67, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_95 :
    m4hi_00_evBoxOk 2 ⟨67, 68, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_96 :
    m4hi_00_evBoxOk 2 ⟨68, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_97 :
    m4hi_00_evBoxOk 2 ⟨69, 70, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_98 :
    m4hi_00_evBoxOk 2 ⟨70, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_99 :
    m4hi_00_evBoxOk 2 ⟨71, 72, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_100 :
    m4hi_00_evBoxOk 2 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_101 :
    m4hi_00_evBoxOk 2 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_102 :
    m4hi_00_evBoxOk 2 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_103 :
    m4hi_00_evBoxOk 2 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_104 :
    m4hi_00_evBoxOk 2 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_105 :
    m4hi_00_evBoxOk 2 ⟨77, 79, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_106 :
    m4hi_00_evBoxOk 2 ⟨79, 81, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_107 :
    m4hi_00_evBoxOk 2 ⟨81, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_108 :
    m4hi_00_evBoxOk 2 ⟨83, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_109 :
    m4hi_00_evBoxOk 2 ⟨85, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_110 :
    m4hi_00_evBoxOk 2 ⟨87, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_111 :
    m4hi_00_evBoxOk 2 ⟨89, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_112 :
    m4hi_00_evBoxOk 2 ⟨91, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_113 :
    m4hi_00_evBoxOk 2 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_114 :
    m4hi_00_evBoxOk 2 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_115 :
    m4hi_00_evBoxOk 2 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_116 :
    m4hi_00_evBoxOk 2 ⟨99, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_117 :
    m4hi_00_evBoxOk 2 ⟨101, 103, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_118 :
    m4hi_00_evBoxOk 2 ⟨103, 105, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_119 :
    m4hi_00_evBoxOk 2 ⟨105, 109, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_120 :
    m4hi_00_evBoxOk 2 ⟨109, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_121 :
    m4hi_00_evBoxOk 2 ⟨113, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_122 :
    m4hi_00_evBoxOk 2 ⟨117, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_123 :
    m4hi_00_evBoxOk 2 ⟨121, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_124 :
    m4hi_00_evBoxOk 2 ⟨125, 129, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_125 :
    m4hi_00_evBoxOk 2 ⟨129, 133, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_126 :
    m4hi_00_evBoxOk 2 ⟨133, 137, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_127 :
    m4hi_00_evBoxOk 2 ⟨137, 141, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_128 :
    m4hi_00_evBoxOk 2 ⟨141, 145, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_129 :
    m4hi_00_evBoxOk 2 ⟨145, 149, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_130 :
    m4hi_00_evBoxOk 2 ⟨149, 153, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_131 :
    m4hi_00_evBoxOk 2 ⟨153, 157, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_132 :
    m4hi_00_evBoxOk 2 ⟨157, 161, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_133 :
    m4hi_00_evBoxOk 2 ⟨161, 165, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_134 :
    m4hi_00_evBoxOk 2 ⟨165, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_135 :
    m4hi_00_evBoxOk 2 ⟨169, 177, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_136 :
    m4hi_00_evBoxOk 2 ⟨177, 185, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_137 :
    m4hi_00_evBoxOk 2 ⟨185, 193, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_138 :
    m4hi_00_evBoxOk 2 ⟨193, 201, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_139 :
    m4hi_00_evBoxOk 2 ⟨201, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_140 :
    m4hi_00_evBoxOk 2 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_141 :
    m4hi_00_evBoxOk 2 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_142 :
    m4hi_00_evBoxOk 2 ⟨225, 233, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_143 :
    m4hi_00_evBoxOk 2 ⟨233, 241, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_144 :
    m4hi_00_evBoxOk 2 ⟨241, 249, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_145 :
    m4hi_00_evBoxOk 2 ⟨249, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_146 :
    m4hi_00_evBoxOk 2 ⟨257, 265, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_147 :
    m4hi_00_evBoxOk 2 ⟨265, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_148 :
    m4hi_00_evBoxOk 2 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_149 :
    m4hi_00_evBoxOk 2 ⟨281, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_150 :
    m4hi_00_evBoxOk 2 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_151 :
    m4hi_00_evBoxOk 2 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_152 :
    m4hi_00_evBoxOk 2 ⟨305, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_00_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      94 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      3 1 (m4hi_00_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_59 <|
  hr
private theorem m4hi_00_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      109 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      94 16 (m4hi_00_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_119 <|
  hr
private theorem m4hi_00_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      109 8 m4hi_00_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_00_ev2_152 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_00_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_00_m11 m4hi_00_m12 m4hi_00_m22
      m4hi_00_m11Col m4hi_00_m12Col m4hi_00_m22Col
      m4hi_00_hsI m4hi_00_hσI m4hi_00_heI
      2 40 1
      3 1 m4hi_00_ev2_boxes = true :=
  m4hi_00_ev2_ok_s0 <|
  m4hi_00_ev2_ok_s1 <|
  m4hi_00_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
