/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od1_s0_0 :
    pcp021_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_1 :
    pcp021_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_2 :
    pcp021_odBoxOk 1
      ⟨17, 18, 8, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_3 :
    pcp021_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_4 :
    pcp021_odBoxOk 1
      ⟨19, 20, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_5 :
    pcp021_odBoxOk 1
      ⟨40, 41, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_6 :
    pcp021_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_7 :
    pcp021_odBoxOk 1
      ⟨21, 22, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_8 :
    pcp021_odBoxOk 1
      ⟨22, 23, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_9 :
    pcp021_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_10 :
    pcp021_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_11 :
    pcp021_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_12 :
    pcp021_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_13 :
    pcp021_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_14 :
    pcp021_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_15 :
    pcp021_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_16 :
    pcp021_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_17 :
    pcp021_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_18 :
    pcp021_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_19 :
    pcp021_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_20 :
    pcp021_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_21 :
    pcp021_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_22 :
    pcp021_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_23 :
    pcp021_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_24 :
    pcp021_odBoxOk 1
      ⟨38, 39, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_25 :
    pcp021_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_26 :
    pcp021_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_27 :
    pcp021_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_28 :
    pcp021_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_29 :
    pcp021_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_30 :
    pcp021_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_31 :
    pcp021_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_32 :
    pcp021_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_33 :
    pcp021_odBoxOk 1
      ⟨47, 48, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_34 :
    pcp021_odBoxOk 1
      ⟨48, 49, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_35 :
    pcp021_odBoxOk 1
      ⟨49, 50, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_36 :
    pcp021_odBoxOk 1
      ⟨50, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_37 :
    pcp021_odBoxOk 1
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_38 :
    pcp021_odBoxOk 1
      ⟨52, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_39 :
    pcp021_odBoxOk 1
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_40 :
    pcp021_odBoxOk 1
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_41 :
    pcp021_odBoxOk 1
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_42 :
    pcp021_odBoxOk 1
      ⟨56, 57, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_43 :
    pcp021_odBoxOk 1
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_44 :
    pcp021_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_45 :
    pcp021_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_46 :
    pcp021_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_47 :
    pcp021_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_48 :
    pcp021_odBoxOk 1
      ⟨62, 63, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_49 :
    pcp021_odBoxOk 1
      ⟨63, 64, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_50 :
    pcp021_odBoxOk 1
      ⟨64, 65, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_51 :
    pcp021_odBoxOk 1
      ⟨65, 66, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_52 :
    pcp021_odBoxOk 1
      ⟨66, 67, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_53 :
    pcp021_odBoxOk 1
      ⟨67, 68, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_54 :
    pcp021_odBoxOk 1
      ⟨68, 69, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_55 :
    pcp021_odBoxOk 1
      ⟨69, 70, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_56 :
    pcp021_odBoxOk 1
      ⟨70, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_57 :
    pcp021_odBoxOk 1
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_58 :
    pcp021_odBoxOk 1
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_59 :
    pcp021_odBoxOk 1
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_60 :
    pcp021_odBoxOk 1
      ⟨74, 75, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_61 :
    pcp021_odBoxOk 1
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_62 :
    pcp021_odBoxOk 1
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_63 :
    pcp021_odBoxOk 1
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_64 :
    pcp021_odBoxOk 1
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_65 :
    pcp021_odBoxOk 1
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_66 :
    pcp021_odBoxOk 1
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_67 :
    pcp021_odBoxOk 1
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_68 :
    pcp021_odBoxOk 1
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_69 :
    pcp021_odBoxOk 1
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_70 :
    pcp021_odBoxOk 1
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_71 :
    pcp021_odBoxOk 1
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_72 :
    pcp021_odBoxOk 1
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_73 :
    pcp021_odBoxOk 1
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_74 :
    pcp021_odBoxOk 1
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_75 :
    pcp021_odBoxOk 1
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_76 :
    pcp021_odBoxOk 1
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_77 :
    pcp021_odBoxOk 1
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_78 :
    pcp021_odBoxOk 1
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_79 :
    pcp021_odBoxOk 1
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_80 :
    pcp021_odBoxOk 1
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_81 :
    pcp021_odBoxOk 1
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_82 :
    pcp021_odBoxOk 1
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_83 :
    pcp021_odBoxOk 1
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_84 :
    pcp021_odBoxOk 1
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_85 :
    pcp021_odBoxOk 1
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_86 :
    pcp021_odBoxOk 1
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_87 :
    pcp021_odBoxOk 1
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_88 :
    pcp021_odBoxOk 1
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_89 :
    pcp021_odBoxOk 1
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_90 :
    pcp021_odBoxOk 1
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_91 :
    pcp021_odBoxOk 1
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_92 :
    pcp021_odBoxOk 1
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_93 :
    pcp021_odBoxOk 1
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_94 :
    pcp021_odBoxOk 1
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_95 :
    pcp021_odBoxOk 1
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_96 :
    pcp021_odBoxOk 1
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_97 :
    pcp021_odBoxOk 1
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_98 :
    pcp021_odBoxOk 1
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_99 :
    pcp021_odBoxOk 1
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_100 :
    pcp021_odBoxOk 1
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_101 :
    pcp021_odBoxOk 1
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_102 :
    pcp021_odBoxOk 1
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_103 :
    pcp021_odBoxOk 1
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_104 :
    pcp021_odBoxOk 1
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_105 :
    pcp021_odBoxOk 1
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_106 :
    pcp021_odBoxOk 1
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_107 :
    pcp021_odBoxOk 1
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_108 :
    pcp021_odBoxOk 1
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_109 :
    pcp021_odBoxOk 1
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_110 :
    pcp021_odBoxOk 1
      ⟨37, 38, 2, 30, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_111 :
    pcp021_odBoxOk 1
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_112 :
    pcp021_odBoxOk 1
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_113 :
    pcp021_odBoxOk 1
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_114 :
    pcp021_odBoxOk 1
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_115 :
    pcp021_odBoxOk 1
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_116 :
    pcp021_odBoxOk 1
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_117 :
    pcp021_odBoxOk 1
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_118 :
    pcp021_odBoxOk 1
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_119 :
    pcp021_odBoxOk 1
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_120 :
    pcp021_odBoxOk 1
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_121 :
    pcp021_odBoxOk 1
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_122 :
    pcp021_odBoxOk 1
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_123 :
    pcp021_odBoxOk 1
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_124 :
    pcp021_odBoxOk 1
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_125 :
    pcp021_odBoxOk 1
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_126 :
    pcp021_odBoxOk 1
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_127 :
    pcp021_odBoxOk 1
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_128 :
    pcp021_odBoxOk 1
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_129 :
    pcp021_odBoxOk 1
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_130 :
    pcp021_odBoxOk 1
      ⟨69, 73, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_131 :
    pcp021_odBoxOk 1
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_132 :
    pcp021_odBoxOk 1
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_133 :
    pcp021_odBoxOk 1
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_134 :
    pcp021_odBoxOk 1
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_135 :
    pcp021_odBoxOk 1
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od1_s0_136 :
    pcp021_odBoxOk 1
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨32, 33, 16, 46, 11, 1, true⟩, ⟨33, 34, 16, 46, 10, 1, true⟩, ⟨17, 18, 8, 46, 12, 1, true⟩,
   ⟨18, 19, 8, 46, 10, 1, true⟩, ⟨19, 20, 8, 46, 9, 1, true⟩, ⟨40, 41, 16, 46, 8, 1, false⟩,
   ⟨41, 42, 16, 46, 8, 1, false⟩, ⟨21, 22, 8, 46, 11, 1, false⟩, ⟨22, 23, 8, 46, 9, 1, false⟩,
   ⟨23, 24, 8, 46, 9, 1, false⟩, ⟨24, 25, 8, 45, 8, 1, false⟩, ⟨25, 26, 8, 45, 8, 1, false⟩,
   ⟨26, 27, 8, 45, 8, 1, false⟩, ⟨27, 28, 8, 45, 8, 1, false⟩, ⟨28, 29, 8, 45, 8, 1, false⟩,
   ⟨29, 30, 8, 45, 8, 1, false⟩, ⟨30, 31, 8, 45, 8, 1, false⟩, ⟨31, 32, 8, 45, 8, 1, false⟩,
   ⟨32, 33, 8, 44, 8, 1, false⟩, ⟨33, 34, 8, 44, 9, 1, false⟩, ⟨34, 35, 8, 44, 9, 1, false⟩,
   ⟨35, 36, 8, 44, 9, 1, false⟩, ⟨36, 37, 8, 44, 9, 1, false⟩, ⟨37, 38, 8, 44, 9, 1, false⟩,
   ⟨38, 39, 8, 44, 9, 1, false⟩, ⟨39, 40, 8, 44, 9, 1, false⟩, ⟨40, 41, 8, 43, 8, 1, false⟩,
   ⟨41, 42, 8, 43, 8, 1, false⟩, ⟨42, 43, 8, 43, 8, 1, false⟩, ⟨43, 44, 8, 43, 8, 1, false⟩,
   ⟨44, 45, 8, 43, 8, 1, false⟩, ⟨45, 46, 8, 43, 8, 1, false⟩, ⟨46, 47, 8, 43, 8, 1, false⟩,
   ⟨47, 48, 8, 43, 7, 1, false⟩, ⟨48, 49, 8, 42, 7, 1, false⟩, ⟨49, 50, 8, 42, 7, 1, false⟩,
   ⟨50, 51, 8, 42, 7, 1, false⟩, ⟨51, 52, 8, 42, 7, 1, false⟩, ⟨52, 53, 8, 42, 7, 1, false⟩,
   ⟨53, 54, 8, 42, 7, 1, false⟩, ⟨54, 55, 8, 42, 7, 1, false⟩, ⟨55, 56, 8, 42, 7, 1, false⟩,
   ⟨56, 57, 8, 41, 7, 1, false⟩, ⟨57, 58, 8, 41, 7, 1, false⟩, ⟨58, 59, 8, 41, 7, 1, false⟩,
   ⟨59, 60, 8, 41, 7, 1, false⟩, ⟨60, 61, 8, 41, 7, 1, false⟩, ⟨61, 62, 8, 41, 7, 1, false⟩,
   ⟨62, 63, 8, 41, 6, 1, false⟩, ⟨63, 64, 8, 41, 6, 1, false⟩, ⟨64, 65, 8, 40, 6, 1, false⟩,
   ⟨65, 66, 8, 40, 6, 1, false⟩, ⟨66, 67, 8, 40, 6, 1, false⟩, ⟨67, 68, 8, 40, 6, 1, false⟩,
   ⟨68, 69, 8, 40, 6, 1, false⟩, ⟨69, 70, 8, 40, 6, 1, false⟩, ⟨70, 71, 8, 40, 6, 1, false⟩,
   ⟨71, 72, 8, 40, 6, 1, false⟩, ⟨72, 73, 8, 39, 6, 1, false⟩, ⟨73, 74, 8, 39, 6, 1, false⟩]
def pcp021_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨74, 75, 8, 39, 6, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩, ⟨76, 77, 8, 39, 7, 1, false⟩,
   ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩, ⟨79, 80, 8, 39, 7, 1, false⟩,
   ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩, ⟨82, 83, 8, 38, 7, 1, false⟩,
   ⟨83, 84, 8, 38, 7, 1, false⟩, ⟨84, 85, 8, 38, 7, 1, false⟩, ⟨85, 86, 8, 38, 7, 1, false⟩,
   ⟨86, 87, 8, 38, 7, 1, false⟩, ⟨87, 88, 8, 38, 7, 1, false⟩, ⟨88, 89, 8, 37, 8, 1, false⟩,
   ⟨89, 90, 8, 37, 8, 1, false⟩, ⟨90, 91, 8, 37, 8, 1, false⟩, ⟨91, 92, 8, 37, 8, 1, false⟩,
   ⟨92, 93, 8, 37, 8, 1, false⟩, ⟨93, 94, 8, 37, 8, 1, false⟩, ⟨94, 95, 8, 37, 8, 1, false⟩,
   ⟨95, 96, 8, 37, 8, 1, false⟩, ⟨96, 97, 8, 36, 8, 1, false⟩, ⟨97, 98, 8, 36, 7, 1, false⟩,
   ⟨98, 99, 8, 36, 7, 1, false⟩, ⟨99, 100, 8, 36, 7, 1, false⟩, ⟨100, 101, 8, 36, 7, 1, false⟩,
   ⟨101, 102, 8, 36, 7, 1, false⟩, ⟨102, 103, 8, 36, 7, 1, false⟩, ⟨103, 104, 8, 36, 6, 1, false⟩,
   ⟨104, 105, 8, 35, 6, 1, false⟩, ⟨105, 106, 8, 35, 6, 1, false⟩, ⟨106, 107, 8, 35, 5, 1, false⟩,
   ⟨107, 108, 8, 35, 5, 1, false⟩, ⟨54, 55, 4, 35, 8, 1, false⟩, ⟨55, 56, 4, 35, 7, 1, false⟩,
   ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩, ⟨58, 59, 4, 34, 6, 1, false⟩,
   ⟨59, 60, 4, 34, 5, 1, false⟩, ⟨60, 61, 4, 33, 5, 1, false⟩, ⟨61, 62, 4, 33, 5, 1, false⟩,
   ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩, ⟨64, 65, 4, 32, 5, 1, false⟩,
   ⟨65, 66, 4, 32, 5, 1, false⟩, ⟨33, 34, 2, 32, 7, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 10, 0, false⟩,
   ⟨38, 39, 2, 29, 6, 0, false⟩, ⟨39, 40, 2, 29, 5, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩,
   ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 44, 2, 27, 4, 0, false⟩,
   ⟨44, 45, 2, 26, 4, 0, false⟩, ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩]
def pcp021_od1_s0_boxes_c2 : List OddFastBox :=
  [⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 4, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩,
   ⟨61, 63, 2, 18, 4, 0, false⟩, ⟨63, 65, 2, 17, 4, 0, false⟩, ⟨65, 67, 2, 16, 4, 0, false⟩,
   ⟨67, 69, 2, 15, 4, 0, false⟩, ⟨69, 73, 2, 14, 7, 1, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩,
   ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
def pcp021_od1_s0_boxes : List OddFastBox :=
  pcp021_od1_s0_boxes_c0 ++ pcp021_od1_s0_boxes_c1 ++ pcp021_od1_s0_boxes_c2
private theorem pcp021_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      74 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      32 16 (pcp021_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_59 <|
  hr
private theorem pcp021_od1_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      49 2 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      74 8 (pcp021_od1_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_119 <|
  hr
private theorem pcp021_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      49 2 pcp021_od1_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od1_s0_136 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 1 48 1 192 4
      32 16 pcp021_od1_s0_boxes = true :=
  pcp021_od1_s0_ok_s0 <|
  pcp021_od1_s0_ok_s1 <|
  pcp021_od1_s0_ok_last

theorem pcp021_od1_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 1
        32 16 192 4) :=
  pcp021_oddSeg 1 32 16 (by decide) 192 4 (by decide)
    pcp021_od1_s0_boxes rfl pcp021_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
