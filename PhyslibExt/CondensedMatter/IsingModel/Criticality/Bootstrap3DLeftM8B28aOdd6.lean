/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B28aCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.34,1.3425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_28a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_28a_od6_0 :
    m8b_28a_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_1 :
    m8b_28a_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_2 :
    m8b_28a_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_3 :
    m8b_28a_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_4 :
    m8b_28a_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_5 :
    m8b_28a_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_6 :
    m8b_28a_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_7 :
    m8b_28a_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_8 :
    m8b_28a_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_9 :
    m8b_28a_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_10 :
    m8b_28a_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_11 :
    m8b_28a_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_12 :
    m8b_28a_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_13 :
    m8b_28a_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_14 :
    m8b_28a_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_15 :
    m8b_28a_odBoxOk 6
      ⟨482, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_16 :
    m8b_28a_odBoxOk 6
      ⟨483, 484, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_17 :
    m8b_28a_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_18 :
    m8b_28a_odBoxOk 6
      ⟨485, 486, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_19 :
    m8b_28a_odBoxOk 6
      ⟨486, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_20 :
    m8b_28a_odBoxOk 6
      ⟨487, 488, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_21 :
    m8b_28a_odBoxOk 6
      ⟨488, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_22 :
    m8b_28a_odBoxOk 6
      ⟨489, 490, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_23 :
    m8b_28a_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_24 :
    m8b_28a_odBoxOk 6
      ⟨491, 492, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_25 :
    m8b_28a_odBoxOk 6
      ⟨246, 247, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_26 :
    m8b_28a_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_27 :
    m8b_28a_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_28 :
    m8b_28a_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_29 :
    m8b_28a_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_30 :
    m8b_28a_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_31 :
    m8b_28a_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_32 :
    m8b_28a_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_33 :
    m8b_28a_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_34 :
    m8b_28a_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_35 :
    m8b_28a_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_36 :
    m8b_28a_odBoxOk 6
      ⟨257, 258, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_37 :
    m8b_28a_odBoxOk 6
      ⟨129, 130, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_38 :
    m8b_28a_odBoxOk 6
      ⟨130, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_39 :
    m8b_28a_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_40 :
    m8b_28a_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_41 :
    m8b_28a_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_42 :
    m8b_28a_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_43 :
    m8b_28a_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_44 :
    m8b_28a_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_45 :
    m8b_28a_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_46 :
    m8b_28a_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_47 :
    m8b_28a_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_48 :
    m8b_28a_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_49 :
    m8b_28a_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_50 :
    m8b_28a_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_51 :
    m8b_28a_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_52 :
    m8b_28a_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_53 :
    m8b_28a_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_54 :
    m8b_28a_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_55 :
    m8b_28a_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_56 :
    m8b_28a_odBoxOk 6
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_57 :
    m8b_28a_odBoxOk 6
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_58 :
    m8b_28a_odBoxOk 6
      ⟨75, 76, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_59 :
    m8b_28a_odBoxOk 6
      ⟨76, 77, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_60 :
    m8b_28a_odBoxOk 6
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_61 :
    m8b_28a_odBoxOk 6
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_62 :
    m8b_28a_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_63 :
    m8b_28a_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_64 :
    m8b_28a_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_65 :
    m8b_28a_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_66 :
    m8b_28a_odBoxOk 6
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_67 :
    m8b_28a_odBoxOk 6
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_68 :
    m8b_28a_odBoxOk 6
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_69 :
    m8b_28a_odBoxOk 6
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_70 :
    m8b_28a_odBoxOk 6
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_71 :
    m8b_28a_odBoxOk 6
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_72 :
    m8b_28a_odBoxOk 6
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_73 :
    m8b_28a_odBoxOk 6
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_74 :
    m8b_28a_odBoxOk 6
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_75 :
    m8b_28a_odBoxOk 6
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_76 :
    m8b_28a_odBoxOk 6
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_77 :
    m8b_28a_odBoxOk 6
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_78 :
    m8b_28a_odBoxOk 6
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_79 :
    m8b_28a_odBoxOk 6
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_80 :
    m8b_28a_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_81 :
    m8b_28a_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_82 :
    m8b_28a_odBoxOk 6
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_83 :
    m8b_28a_odBoxOk 6
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_84 :
    m8b_28a_odBoxOk 6
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_85 :
    m8b_28a_odBoxOk 6
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_86 :
    m8b_28a_odBoxOk 6
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_87 :
    m8b_28a_odBoxOk 6
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_88 :
    m8b_28a_odBoxOk 6
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_89 :
    m8b_28a_odBoxOk 6
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_90 :
    m8b_28a_odBoxOk 6
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_91 :
    m8b_28a_odBoxOk 6
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_92 :
    m8b_28a_odBoxOk 6
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_93 :
    m8b_28a_odBoxOk 6
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_94 :
    m8b_28a_odBoxOk 6
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_95 :
    m8b_28a_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_96 :
    m8b_28a_odBoxOk 6
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_97 :
    m8b_28a_odBoxOk 6
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_98 :
    m8b_28a_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_99 :
    m8b_28a_odBoxOk 6
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_100 :
    m8b_28a_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_101 :
    m8b_28a_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_102 :
    m8b_28a_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_103 :
    m8b_28a_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_104 :
    m8b_28a_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_105 :
    m8b_28a_odBoxOk 6
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_106 :
    m8b_28a_odBoxOk 6
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_107 :
    m8b_28a_odBoxOk 6
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_108 :
    m8b_28a_odBoxOk 6
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_109 :
    m8b_28a_odBoxOk 6
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_110 :
    m8b_28a_odBoxOk 6
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_111 :
    m8b_28a_odBoxOk 6
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_112 :
    m8b_28a_odBoxOk 6
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_113 :
    m8b_28a_odBoxOk 6
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_114 :
    m8b_28a_odBoxOk 6
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_115 :
    m8b_28a_odBoxOk 6
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_116 :
    m8b_28a_odBoxOk 6
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_117 :
    m8b_28a_odBoxOk 6
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_118 :
    m8b_28a_odBoxOk 6
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_119 :
    m8b_28a_odBoxOk 6
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_120 :
    m8b_28a_odBoxOk 6
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_121 :
    m8b_28a_odBoxOk 6
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_122 :
    m8b_28a_odBoxOk 6
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_123 :
    m8b_28a_odBoxOk 6
      ⟨49, 50, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_124 :
    m8b_28a_odBoxOk 6
      ⟨50, 51, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_125 :
    m8b_28a_odBoxOk 6
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_126 :
    m8b_28a_odBoxOk 6
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_127 :
    m8b_28a_odBoxOk 6
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_128 :
    m8b_28a_odBoxOk 6
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_129 :
    m8b_28a_odBoxOk 6
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_130 :
    m8b_28a_odBoxOk 6
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_131 :
    m8b_28a_odBoxOk 6
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_132 :
    m8b_28a_odBoxOk 6
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_133 :
    m8b_28a_odBoxOk 6
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_134 :
    m8b_28a_odBoxOk 6
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_135 :
    m8b_28a_odBoxOk 6
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_136 :
    m8b_28a_odBoxOk 6
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_137 :
    m8b_28a_odBoxOk 6
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_138 :
    m8b_28a_odBoxOk 6
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_139 :
    m8b_28a_odBoxOk 6
      ⟨79, 83, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_140 :
    m8b_28a_odBoxOk 6
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_141 :
    m8b_28a_odBoxOk 6
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_142 :
    m8b_28a_odBoxOk 6
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_143 :
    m8b_28a_odBoxOk 6
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      77 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      7 1 (m8b_28a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_59 <|
  hr
private theorem m8b_28a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      46 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      77 8 (m8b_28a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_119 <|
  hr
private theorem m8b_28a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      46 2 m8b_28a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28a_od6_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_28a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28a_pPos m8b_28a_pNeg m8b_28a_pPosCol m8b_28a_pNegCol
      1032 1034 2680 2685 2000 6
      48 1
      7 1 m8b_28a_od6_boxes = true :=
  m8b_28a_od6_ok_s0 <|
  m8b_28a_od6_ok_s1 <|
  m8b_28a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
