/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 4 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od4_0 :
    sms2_00_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_1 :
    sms2_00_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_2 :
    sms2_00_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_3 :
    sms2_00_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_4 :
    sms2_00_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_5 :
    sms2_00_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_6 :
    sms2_00_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_7 :
    sms2_00_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_8 :
    sms2_00_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_9 :
    sms2_00_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_10 :
    sms2_00_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_11 :
    sms2_00_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_12 :
    sms2_00_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_13 :
    sms2_00_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_14 :
    sms2_00_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_15 :
    sms2_00_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_16 :
    sms2_00_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_17 :
    sms2_00_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_18 :
    sms2_00_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_19 :
    sms2_00_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_20 :
    sms2_00_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_21 :
    sms2_00_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_22 :
    sms2_00_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_23 :
    sms2_00_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_24 :
    sms2_00_odBoxOk 4
      ⟨393, 394, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_25 :
    sms2_00_odBoxOk 4
      ⟨197, 198, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_26 :
    sms2_00_odBoxOk 4
      ⟨198, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_27 :
    sms2_00_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_28 :
    sms2_00_odBoxOk 4
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_29 :
    sms2_00_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_30 :
    sms2_00_odBoxOk 4
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_31 :
    sms2_00_odBoxOk 4
      ⟨203, 204, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_32 :
    sms2_00_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_33 :
    sms2_00_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_34 :
    sms2_00_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_35 :
    sms2_00_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_36 :
    sms2_00_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_37 :
    sms2_00_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_38 :
    sms2_00_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_39 :
    sms2_00_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_40 :
    sms2_00_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_41 :
    sms2_00_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_42 :
    sms2_00_odBoxOk 4
      ⟨56, 57, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_43 :
    sms2_00_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_44 :
    sms2_00_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_45 :
    sms2_00_odBoxOk 4
      ⟨59, 60, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_46 :
    sms2_00_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_47 :
    sms2_00_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_48 :
    sms2_00_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_49 :
    sms2_00_odBoxOk 4
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_50 :
    sms2_00_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_51 :
    sms2_00_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_52 :
    sms2_00_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_53 :
    sms2_00_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_54 :
    sms2_00_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_55 :
    sms2_00_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_56 :
    sms2_00_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_57 :
    sms2_00_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_58 :
    sms2_00_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_59 :
    sms2_00_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_60 :
    sms2_00_odBoxOk 4
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_61 :
    sms2_00_odBoxOk 4
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_62 :
    sms2_00_odBoxOk 4
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_63 :
    sms2_00_odBoxOk 4
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_64 :
    sms2_00_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_65 :
    sms2_00_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_66 :
    sms2_00_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_67 :
    sms2_00_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_68 :
    sms2_00_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_69 :
    sms2_00_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_70 :
    sms2_00_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_71 :
    sms2_00_odBoxOk 4
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_72 :
    sms2_00_odBoxOk 4
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_73 :
    sms2_00_odBoxOk 4
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_74 :
    sms2_00_odBoxOk 4
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_75 :
    sms2_00_odBoxOk 4
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_76 :
    sms2_00_odBoxOk 4
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_77 :
    sms2_00_odBoxOk 4
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_78 :
    sms2_00_odBoxOk 4
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_79 :
    sms2_00_odBoxOk 4
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_80 :
    sms2_00_odBoxOk 4
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_81 :
    sms2_00_odBoxOk 4
      ⟨95, 96, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_82 :
    sms2_00_odBoxOk 4
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_83 :
    sms2_00_odBoxOk 4
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_84 :
    sms2_00_odBoxOk 4
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_85 :
    sms2_00_odBoxOk 4
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_86 :
    sms2_00_odBoxOk 4
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_87 :
    sms2_00_odBoxOk 4
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_88 :
    sms2_00_odBoxOk 4
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_89 :
    sms2_00_odBoxOk 4
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_90 :
    sms2_00_odBoxOk 4
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_91 :
    sms2_00_odBoxOk 4
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_92 :
    sms2_00_odBoxOk 4
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_93 :
    sms2_00_odBoxOk 4
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_94 :
    sms2_00_odBoxOk 4
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_95 :
    sms2_00_odBoxOk 4
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_96 :
    sms2_00_odBoxOk 4
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_97 :
    sms2_00_odBoxOk 4
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_98 :
    sms2_00_odBoxOk 4
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_99 :
    sms2_00_odBoxOk 4
      ⟨34, 35, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_100 :
    sms2_00_odBoxOk 4
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_101 :
    sms2_00_odBoxOk 4
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_102 :
    sms2_00_odBoxOk 4
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_103 :
    sms2_00_odBoxOk 4
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_104 :
    sms2_00_odBoxOk 4
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_105 :
    sms2_00_odBoxOk 4
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_106 :
    sms2_00_odBoxOk 4
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_107 :
    sms2_00_odBoxOk 4
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_108 :
    sms2_00_odBoxOk 4
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_109 :
    sms2_00_odBoxOk 4
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_110 :
    sms2_00_odBoxOk 4
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_111 :
    sms2_00_odBoxOk 4
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_112 :
    sms2_00_odBoxOk 4
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_113 :
    sms2_00_odBoxOk 4
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_114 :
    sms2_00_odBoxOk 4
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_115 :
    sms2_00_odBoxOk 4
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_116 :
    sms2_00_odBoxOk 4
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_117 :
    sms2_00_odBoxOk 4
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_118 :
    sms2_00_odBoxOk 4
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_119 :
    sms2_00_odBoxOk 4
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_120 :
    sms2_00_odBoxOk 4
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_121 :
    sms2_00_odBoxOk 4
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_122 :
    sms2_00_odBoxOk 4
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_123 :
    sms2_00_odBoxOk 4
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_124 :
    sms2_00_odBoxOk 4
      ⟨73, 77, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_125 :
    sms2_00_odBoxOk 4
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_126 :
    sms2_00_odBoxOk 4
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_127 :
    sms2_00_odBoxOk 4
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_128 :
    sms2_00_odBoxOk 4
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_129 :
    sms2_00_odBoxOk 4
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      74 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      5 1 (sms2_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_59 <|
  hr
private theorem sms2_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      65 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      74 8 (sms2_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_119 <|
  hr
private theorem sms2_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      65 2 sms2_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od4_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 4
      48 1
      5 1 sms2_00_od4_boxes = true :=
  sms2_00_od4_ok_s0 <|
  sms2_00_od4_ok_s1 <|
  sms2_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
