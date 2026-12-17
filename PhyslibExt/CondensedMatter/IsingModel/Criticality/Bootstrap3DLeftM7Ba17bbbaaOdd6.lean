/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbaaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.514625]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7ba_17bbbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbaa_od6_0 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_1 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_2 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_3 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_4 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_5 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_6 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_7 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_8 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_9 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨237, 238, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_10 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_11 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_12 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_13 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_14 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_15 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_16 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_17 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨483, 484, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_18 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_19 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_20 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_21 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_22 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_23 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_24 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨124, 125, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_25 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_26 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_27 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_28 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_29 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_30 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_31 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_32 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨66, 67, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_33 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_34 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_35 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_36 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_37 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_38 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_39 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_40 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_41 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_42 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_43 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_44 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_45 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_46 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_47 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_48 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_49 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_50 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_51 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_52 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_53 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_54 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_55 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_56 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_57 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_58 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_59 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_60 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_61 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_62 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_63 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_64 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨98, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_65 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨99, 100, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_66 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨100, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_67 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_68 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨51, 52, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_69 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_70 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_71 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_72 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_73 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_74 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_75 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_76 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_77 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_78 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨61, 62, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_79 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_80 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨63, 64, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_81 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_82 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_83 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_84 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_85 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_86 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_87 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_88 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_89 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_90 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_91 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_92 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_93 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_94 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_95 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_96 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_97 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_98 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_99 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_100 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_101 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_102 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_103 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_104 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_105 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_106 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_107 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_108 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_109 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_110 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_111 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_112 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_113 :
    m7ba_17bbbaa_odBoxOk 6
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 6
      48 1
      94 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 6
      48 1
      7 1 (m7ba_17bbbaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_59 <|
  hr
private theorem m7ba_17bbbaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 6
      48 1
      94 8 m7ba_17bbbaa_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od6_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 6
      48 1
      7 1 m7ba_17bbbaa_od6_boxes = true :=
  m7ba_17bbbaa_od6_ok_s0 <|
  m7ba_17bbbaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
