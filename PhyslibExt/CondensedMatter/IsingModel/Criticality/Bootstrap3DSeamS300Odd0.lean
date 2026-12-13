/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 0 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od0_0 :
    sms3_00_odBoxOk 0
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_1 :
    sms3_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_2 :
    sms3_00_odBoxOk 0
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_3 :
    sms3_00_odBoxOk 0
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_4 :
    sms3_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_5 :
    sms3_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_6 :
    sms3_00_odBoxOk 0
      ⟨30, 31, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_7 :
    sms3_00_odBoxOk 0
      ⟨31, 32, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_8 :
    sms3_00_odBoxOk 0
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_9 :
    sms3_00_odBoxOk 0
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_10 :
    sms3_00_odBoxOk 0
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_11 :
    sms3_00_odBoxOk 0
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_12 :
    sms3_00_odBoxOk 0
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_13 :
    sms3_00_odBoxOk 0
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_14 :
    sms3_00_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_15 :
    sms3_00_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_16 :
    sms3_00_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_17 :
    sms3_00_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_18 :
    sms3_00_odBoxOk 0
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_19 :
    sms3_00_odBoxOk 0
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_20 :
    sms3_00_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_21 :
    sms3_00_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_22 :
    sms3_00_odBoxOk 0
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_23 :
    sms3_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_24 :
    sms3_00_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_25 :
    sms3_00_odBoxOk 0
      ⟨49, 50, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_26 :
    sms3_00_odBoxOk 0
      ⟨50, 51, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_27 :
    sms3_00_odBoxOk 0
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_28 :
    sms3_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_29 :
    sms3_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_30 :
    sms3_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_31 :
    sms3_00_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_32 :
    sms3_00_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_33 :
    sms3_00_odBoxOk 0
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_34 :
    sms3_00_odBoxOk 0
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_35 :
    sms3_00_odBoxOk 0
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_36 :
    sms3_00_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_37 :
    sms3_00_odBoxOk 0
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_38 :
    sms3_00_odBoxOk 0
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_39 :
    sms3_00_odBoxOk 0
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_40 :
    sms3_00_odBoxOk 0
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_41 :
    sms3_00_odBoxOk 0
      ⟨225, 226, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_42 :
    sms3_00_odBoxOk 0
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_43 :
    sms3_00_odBoxOk 0
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_44 :
    sms3_00_odBoxOk 0
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_45 :
    sms3_00_odBoxOk 0
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_46 :
    sms3_00_odBoxOk 0
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_47 :
    sms3_00_odBoxOk 0
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_48 :
    sms3_00_odBoxOk 0
      ⟨229, 230, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_49 :
    sms3_00_odBoxOk 0
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_50 :
    sms3_00_odBoxOk 0
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_51 :
    sms3_00_odBoxOk 0
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_52 :
    sms3_00_odBoxOk 0
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_53 :
    sms3_00_odBoxOk 0
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_54 :
    sms3_00_odBoxOk 0
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_55 :
    sms3_00_odBoxOk 0
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_56 :
    sms3_00_odBoxOk 0
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_57 :
    sms3_00_odBoxOk 0
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_58 :
    sms3_00_odBoxOk 0
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_59 :
    sms3_00_odBoxOk 0
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_60 :
    sms3_00_odBoxOk 0
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_61 :
    sms3_00_odBoxOk 0
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_62 :
    sms3_00_odBoxOk 0
      ⟨125, 126, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_63 :
    sms3_00_odBoxOk 0
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_64 :
    sms3_00_odBoxOk 0
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_65 :
    sms3_00_odBoxOk 0
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_66 :
    sms3_00_odBoxOk 0
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_67 :
    sms3_00_odBoxOk 0
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_68 :
    sms3_00_odBoxOk 0
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_69 :
    sms3_00_odBoxOk 0
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_70 :
    sms3_00_odBoxOk 0
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_71 :
    sms3_00_odBoxOk 0
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_72 :
    sms3_00_odBoxOk 0
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_73 :
    sms3_00_odBoxOk 0
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_74 :
    sms3_00_odBoxOk 0
      ⟨37, 38, 4, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_75 :
    sms3_00_odBoxOk 0
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_76 :
    sms3_00_odBoxOk 0
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_77 :
    sms3_00_odBoxOk 0
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_78 :
    sms3_00_odBoxOk 0
      ⟨41, 42, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_79 :
    sms3_00_odBoxOk 0
      ⟨42, 43, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_80 :
    sms3_00_odBoxOk 0
      ⟨43, 44, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_81 :
    sms3_00_odBoxOk 0
      ⟨44, 45, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_82 :
    sms3_00_odBoxOk 0
      ⟨45, 46, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_83 :
    sms3_00_odBoxOk 0
      ⟨46, 47, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_84 :
    sms3_00_odBoxOk 0
      ⟨47, 48, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_85 :
    sms3_00_odBoxOk 0
      ⟨48, 49, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_86 :
    sms3_00_odBoxOk 0
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_87 :
    sms3_00_odBoxOk 0
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_88 :
    sms3_00_odBoxOk 0
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_89 :
    sms3_00_odBoxOk 0
      ⟨26, 27, 2, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_90 :
    sms3_00_odBoxOk 0
      ⟨27, 28, 2, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_91 :
    sms3_00_odBoxOk 0
      ⟨28, 29, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_92 :
    sms3_00_odBoxOk 0
      ⟨29, 30, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_93 :
    sms3_00_odBoxOk 0
      ⟨30, 31, 2, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_94 :
    sms3_00_odBoxOk 0
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_95 :
    sms3_00_odBoxOk 0
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_96 :
    sms3_00_odBoxOk 0
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_97 :
    sms3_00_odBoxOk 0
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_98 :
    sms3_00_odBoxOk 0
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_99 :
    sms3_00_odBoxOk 0
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_100 :
    sms3_00_odBoxOk 0
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_101 :
    sms3_00_odBoxOk 0
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_102 :
    sms3_00_odBoxOk 0
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_103 :
    sms3_00_odBoxOk 0
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_104 :
    sms3_00_odBoxOk 0
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_105 :
    sms3_00_odBoxOk 0
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_106 :
    sms3_00_odBoxOk 0
      ⟨22, 23, 1, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_107 :
    sms3_00_odBoxOk 0
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_108 :
    sms3_00_odBoxOk 0
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_109 :
    sms3_00_odBoxOk 0
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_110 :
    sms3_00_odBoxOk 0
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_111 :
    sms3_00_odBoxOk 0
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_112 :
    sms3_00_odBoxOk 0
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_113 :
    sms3_00_odBoxOk 0
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_114 :
    sms3_00_odBoxOk 0
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_115 :
    sms3_00_odBoxOk 0
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_116 :
    sms3_00_odBoxOk 0
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_117 :
    sms3_00_odBoxOk 0
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_118 :
    sms3_00_odBoxOk 0
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_119 :
    sms3_00_odBoxOk 0
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_120 :
    sms3_00_odBoxOk 0
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_121 :
    sms3_00_odBoxOk 0
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_122 :
    sms3_00_odBoxOk 0
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_123 :
    sms3_00_odBoxOk 0
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_124 :
    sms3_00_odBoxOk 0
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_125 :
    sms3_00_odBoxOk 0
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      123 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      3 1 (sms3_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_59 <|
  hr
private theorem sms3_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      36 1 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      123 16 (sms3_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_119 <|
  hr
private theorem sms3_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      36 1 sms3_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od0_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 0
      48 1
      3 1 sms3_00_od0_boxes = true :=
  sms3_00_od0_ok_s0 <|
  sms3_00_od0_ok_s1 <|
  sms3_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
