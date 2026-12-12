/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407aaCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5177]x[1.355,1.3575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_07aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_07aa_od6_0 :
    b4_07aa_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_1 :
    b4_07aa_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_2 :
    b4_07aa_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_3 :
    b4_07aa_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_4 :
    b4_07aa_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_5 :
    b4_07aa_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_6 :
    b4_07aa_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_7 :
    b4_07aa_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_8 :
    b4_07aa_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_9 :
    b4_07aa_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_10 :
    b4_07aa_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_11 :
    b4_07aa_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_12 :
    b4_07aa_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_13 :
    b4_07aa_odBoxOk 6
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_14 :
    b4_07aa_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_15 :
    b4_07aa_odBoxOk 6
      ⟨242, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_16 :
    b4_07aa_odBoxOk 6
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_17 :
    b4_07aa_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_18 :
    b4_07aa_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_19 :
    b4_07aa_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_20 :
    b4_07aa_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_21 :
    b4_07aa_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_22 :
    b4_07aa_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_23 :
    b4_07aa_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_24 :
    b4_07aa_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_25 :
    b4_07aa_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_26 :
    b4_07aa_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_27 :
    b4_07aa_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_28 :
    b4_07aa_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_29 :
    b4_07aa_odBoxOk 6
      ⟨128, 129, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_30 :
    b4_07aa_odBoxOk 6
      ⟨129, 130, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_31 :
    b4_07aa_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_32 :
    b4_07aa_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_33 :
    b4_07aa_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_34 :
    b4_07aa_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_35 :
    b4_07aa_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_36 :
    b4_07aa_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_37 :
    b4_07aa_odBoxOk 6
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_38 :
    b4_07aa_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_39 :
    b4_07aa_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_40 :
    b4_07aa_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_41 :
    b4_07aa_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_42 :
    b4_07aa_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_43 :
    b4_07aa_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_44 :
    b4_07aa_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_45 :
    b4_07aa_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_46 :
    b4_07aa_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_47 :
    b4_07aa_odBoxOk 6
      ⟨73, 74, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_48 :
    b4_07aa_odBoxOk 6
      ⟨74, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_49 :
    b4_07aa_odBoxOk 6
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_50 :
    b4_07aa_odBoxOk 6
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_51 :
    b4_07aa_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_52 :
    b4_07aa_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_53 :
    b4_07aa_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_54 :
    b4_07aa_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_55 :
    b4_07aa_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_56 :
    b4_07aa_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_57 :
    b4_07aa_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_58 :
    b4_07aa_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_59 :
    b4_07aa_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_60 :
    b4_07aa_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_61 :
    b4_07aa_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_62 :
    b4_07aa_odBoxOk 6
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_63 :
    b4_07aa_odBoxOk 6
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_64 :
    b4_07aa_odBoxOk 6
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_65 :
    b4_07aa_odBoxOk 6
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_66 :
    b4_07aa_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_67 :
    b4_07aa_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_68 :
    b4_07aa_odBoxOk 6
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_69 :
    b4_07aa_odBoxOk 6
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_70 :
    b4_07aa_odBoxOk 6
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_71 :
    b4_07aa_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_72 :
    b4_07aa_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_73 :
    b4_07aa_odBoxOk 6
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_74 :
    b4_07aa_odBoxOk 6
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_75 :
    b4_07aa_odBoxOk 6
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_76 :
    b4_07aa_odBoxOk 6
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_77 :
    b4_07aa_odBoxOk 6
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_78 :
    b4_07aa_odBoxOk 6
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_79 :
    b4_07aa_odBoxOk 6
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_80 :
    b4_07aa_odBoxOk 6
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_81 :
    b4_07aa_odBoxOk 6
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_82 :
    b4_07aa_odBoxOk 6
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_83 :
    b4_07aa_odBoxOk 6
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_84 :
    b4_07aa_odBoxOk 6
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_85 :
    b4_07aa_odBoxOk 6
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_86 :
    b4_07aa_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_87 :
    b4_07aa_odBoxOk 6
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_88 :
    b4_07aa_odBoxOk 6
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_89 :
    b4_07aa_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_90 :
    b4_07aa_odBoxOk 6
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_91 :
    b4_07aa_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_92 :
    b4_07aa_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_93 :
    b4_07aa_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_94 :
    b4_07aa_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_95 :
    b4_07aa_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_96 :
    b4_07aa_odBoxOk 6
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_97 :
    b4_07aa_odBoxOk 6
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_98 :
    b4_07aa_odBoxOk 6
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_99 :
    b4_07aa_odBoxOk 6
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_100 :
    b4_07aa_odBoxOk 6
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_101 :
    b4_07aa_odBoxOk 6
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_102 :
    b4_07aa_odBoxOk 6
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_103 :
    b4_07aa_odBoxOk 6
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_104 :
    b4_07aa_odBoxOk 6
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_105 :
    b4_07aa_odBoxOk 6
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_106 :
    b4_07aa_odBoxOk 6
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_107 :
    b4_07aa_odBoxOk 6
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_108 :
    b4_07aa_odBoxOk 6
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_109 :
    b4_07aa_odBoxOk 6
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_110 :
    b4_07aa_odBoxOk 6
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_111 :
    b4_07aa_odBoxOk 6
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_112 :
    b4_07aa_odBoxOk 6
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_113 :
    b4_07aa_odBoxOk 6
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_114 :
    b4_07aa_odBoxOk 6
      ⟨49, 50, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_115 :
    b4_07aa_odBoxOk 6
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_116 :
    b4_07aa_odBoxOk 6
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_117 :
    b4_07aa_odBoxOk 6
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_118 :
    b4_07aa_odBoxOk 6
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_119 :
    b4_07aa_odBoxOk 6
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_120 :
    b4_07aa_odBoxOk 6
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_121 :
    b4_07aa_odBoxOk 6
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_122 :
    b4_07aa_odBoxOk 6
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_123 :
    b4_07aa_odBoxOk 6
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_124 :
    b4_07aa_odBoxOk 6
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_125 :
    b4_07aa_odBoxOk 6
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_126 :
    b4_07aa_odBoxOk 6
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_127 :
    b4_07aa_odBoxOk 6
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_128 :
    b4_07aa_odBoxOk 6
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_129 :
    b4_07aa_odBoxOk 6
      ⟨39, 41, 1, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_130 :
    b4_07aa_odBoxOk 6
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_131 :
    b4_07aa_odBoxOk 6
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_132 :
    b4_07aa_odBoxOk 6
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_133 :
    b4_07aa_odBoxOk 6
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_07aa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      86 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      7 1 (b4_07aa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_59 <|
  hr
private theorem b4_07aa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      30 1 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      86 8 (b4_07aa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_119 <|
  hr
private theorem b4_07aa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      30 1 b4_07aa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_07aa_od6_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_07aa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_07aa_pPos b4_07aa_pNeg b4_07aa_pPosCol b4_07aa_pNegCol
      5170 5177 13550 13575 10000 6
      48 1
      7 1 b4_07aa_od6_boxes = true :=
  b4_07aa_od6_ok_s0 <|
  b4_07aa_od6_ok_s1 <|
  b4_07aa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
