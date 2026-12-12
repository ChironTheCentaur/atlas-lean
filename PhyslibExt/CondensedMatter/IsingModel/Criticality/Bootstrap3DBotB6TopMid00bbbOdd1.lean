/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbCore

/-!
# Mixed Odd Chunk 1 for `[0.517131,0.517175]x[1.399063,1.399125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6tm_00bbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00bbb_od1_0 :
    b6tm_00bbb_odBoxOk 1
      ⟨64, 65, 32, 58, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_1 :
    b6tm_00bbb_odBoxOk 1
      ⟨65, 66, 32, 58, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_2 :
    b6tm_00bbb_odBoxOk 1
      ⟨66, 67, 32, 58, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_3 :
    b6tm_00bbb_odBoxOk 1
      ⟨67, 68, 32, 58, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_4 :
    b6tm_00bbb_odBoxOk 1
      ⟨68, 69, 32, 58, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_5 :
    b6tm_00bbb_odBoxOk 1
      ⟨69, 70, 32, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_6 :
    b6tm_00bbb_odBoxOk 1
      ⟨35, 36, 16, 58, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_7 :
    b6tm_00bbb_odBoxOk 1
      ⟨36, 37, 16, 58, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_8 :
    b6tm_00bbb_odBoxOk 1
      ⟨37, 38, 16, 58, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_9 :
    b6tm_00bbb_odBoxOk 1
      ⟨38, 39, 16, 58, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_10 :
    b6tm_00bbb_odBoxOk 1
      ⟨39, 40, 16, 58, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_11 :
    b6tm_00bbb_odBoxOk 1
      ⟨80, 81, 32, 58, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_12 :
    b6tm_00bbb_odBoxOk 1
      ⟨81, 82, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_13 :
    b6tm_00bbb_odBoxOk 1
      ⟨82, 83, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_14 :
    b6tm_00bbb_odBoxOk 1
      ⟨83, 84, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_15 :
    b6tm_00bbb_odBoxOk 1
      ⟨84, 85, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_16 :
    b6tm_00bbb_odBoxOk 1
      ⟨85, 86, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_17 :
    b6tm_00bbb_odBoxOk 1
      ⟨86, 87, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_18 :
    b6tm_00bbb_odBoxOk 1
      ⟨87, 88, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_19 :
    b6tm_00bbb_odBoxOk 1
      ⟨88, 89, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_20 :
    b6tm_00bbb_odBoxOk 1
      ⟨89, 90, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_21 :
    b6tm_00bbb_odBoxOk 1
      ⟨45, 46, 16, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_22 :
    b6tm_00bbb_odBoxOk 1
      ⟨46, 47, 16, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_23 :
    b6tm_00bbb_odBoxOk 1
      ⟨47, 48, 16, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_24 :
    b6tm_00bbb_odBoxOk 1
      ⟨48, 49, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_25 :
    b6tm_00bbb_odBoxOk 1
      ⟨49, 50, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_26 :
    b6tm_00bbb_odBoxOk 1
      ⟨50, 51, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_27 :
    b6tm_00bbb_odBoxOk 1
      ⟨51, 52, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_28 :
    b6tm_00bbb_odBoxOk 1
      ⟨52, 53, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_29 :
    b6tm_00bbb_odBoxOk 1
      ⟨53, 54, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_30 :
    b6tm_00bbb_odBoxOk 1
      ⟨54, 55, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_31 :
    b6tm_00bbb_odBoxOk 1
      ⟨55, 56, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_32 :
    b6tm_00bbb_odBoxOk 1
      ⟨56, 57, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_33 :
    b6tm_00bbb_odBoxOk 1
      ⟨57, 58, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_34 :
    b6tm_00bbb_odBoxOk 1
      ⟨58, 59, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_35 :
    b6tm_00bbb_odBoxOk 1
      ⟨59, 60, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_36 :
    b6tm_00bbb_odBoxOk 1
      ⟨60, 61, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_37 :
    b6tm_00bbb_odBoxOk 1
      ⟨61, 62, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_38 :
    b6tm_00bbb_odBoxOk 1
      ⟨62, 63, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_39 :
    b6tm_00bbb_odBoxOk 1
      ⟨63, 64, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_40 :
    b6tm_00bbb_odBoxOk 1
      ⟨64, 65, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_41 :
    b6tm_00bbb_odBoxOk 1
      ⟨65, 66, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_42 :
    b6tm_00bbb_odBoxOk 1
      ⟨66, 67, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_43 :
    b6tm_00bbb_odBoxOk 1
      ⟨67, 68, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_44 :
    b6tm_00bbb_odBoxOk 1
      ⟨68, 69, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_45 :
    b6tm_00bbb_odBoxOk 1
      ⟨69, 70, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_46 :
    b6tm_00bbb_odBoxOk 1
      ⟨70, 71, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_47 :
    b6tm_00bbb_odBoxOk 1
      ⟨71, 72, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_48 :
    b6tm_00bbb_odBoxOk 1
      ⟨72, 73, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_49 :
    b6tm_00bbb_odBoxOk 1
      ⟨73, 74, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_50 :
    b6tm_00bbb_odBoxOk 1
      ⟨74, 75, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_51 :
    b6tm_00bbb_odBoxOk 1
      ⟨75, 76, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_52 :
    b6tm_00bbb_odBoxOk 1
      ⟨76, 77, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_53 :
    b6tm_00bbb_odBoxOk 1
      ⟨77, 78, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_54 :
    b6tm_00bbb_odBoxOk 1
      ⟨78, 79, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_55 :
    b6tm_00bbb_odBoxOk 1
      ⟨79, 80, 16, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_56 :
    b6tm_00bbb_odBoxOk 1
      ⟨80, 81, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_57 :
    b6tm_00bbb_odBoxOk 1
      ⟨81, 82, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_58 :
    b6tm_00bbb_odBoxOk 1
      ⟨82, 83, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_59 :
    b6tm_00bbb_odBoxOk 1
      ⟨83, 84, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_60 :
    b6tm_00bbb_odBoxOk 1
      ⟨84, 85, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_61 :
    b6tm_00bbb_odBoxOk 1
      ⟨85, 86, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_62 :
    b6tm_00bbb_odBoxOk 1
      ⟨86, 87, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_63 :
    b6tm_00bbb_odBoxOk 1
      ⟨87, 88, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_64 :
    b6tm_00bbb_odBoxOk 1
      ⟨88, 89, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_65 :
    b6tm_00bbb_odBoxOk 1
      ⟨89, 90, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_66 :
    b6tm_00bbb_odBoxOk 1
      ⟨90, 91, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_67 :
    b6tm_00bbb_odBoxOk 1
      ⟨91, 92, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_68 :
    b6tm_00bbb_odBoxOk 1
      ⟨92, 93, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_69 :
    b6tm_00bbb_odBoxOk 1
      ⟨93, 94, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_70 :
    b6tm_00bbb_odBoxOk 1
      ⟨94, 95, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_71 :
    b6tm_00bbb_odBoxOk 1
      ⟨95, 96, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_72 :
    b6tm_00bbb_odBoxOk 1
      ⟨96, 97, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_73 :
    b6tm_00bbb_odBoxOk 1
      ⟨97, 98, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_74 :
    b6tm_00bbb_odBoxOk 1
      ⟨98, 99, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_75 :
    b6tm_00bbb_odBoxOk 1
      ⟨99, 100, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_76 :
    b6tm_00bbb_odBoxOk 1
      ⟨100, 101, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_77 :
    b6tm_00bbb_odBoxOk 1
      ⟨101, 102, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_78 :
    b6tm_00bbb_odBoxOk 1
      ⟨102, 103, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_79 :
    b6tm_00bbb_odBoxOk 1
      ⟨103, 104, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_80 :
    b6tm_00bbb_odBoxOk 1
      ⟨104, 105, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_81 :
    b6tm_00bbb_odBoxOk 1
      ⟨105, 106, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_82 :
    b6tm_00bbb_odBoxOk 1
      ⟨106, 107, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_83 :
    b6tm_00bbb_odBoxOk 1
      ⟨107, 108, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_84 :
    b6tm_00bbb_odBoxOk 1
      ⟨108, 109, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_85 :
    b6tm_00bbb_odBoxOk 1
      ⟨109, 110, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_86 :
    b6tm_00bbb_odBoxOk 1
      ⟨110, 111, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_87 :
    b6tm_00bbb_odBoxOk 1
      ⟨111, 112, 16, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_88 :
    b6tm_00bbb_odBoxOk 1
      ⟨112, 113, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_89 :
    b6tm_00bbb_odBoxOk 1
      ⟨113, 114, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_90 :
    b6tm_00bbb_odBoxOk 1
      ⟨114, 115, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_91 :
    b6tm_00bbb_odBoxOk 1
      ⟨115, 116, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_92 :
    b6tm_00bbb_odBoxOk 1
      ⟨116, 117, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_93 :
    b6tm_00bbb_odBoxOk 1
      ⟨117, 118, 16, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_94 :
    b6tm_00bbb_odBoxOk 1
      ⟨118, 119, 16, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_95 :
    b6tm_00bbb_odBoxOk 1
      ⟨119, 120, 16, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_96 :
    b6tm_00bbb_odBoxOk 1
      ⟨120, 121, 16, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_97 :
    b6tm_00bbb_odBoxOk 1
      ⟨242, 243, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_98 :
    b6tm_00bbb_odBoxOk 1
      ⟨243, 244, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_99 :
    b6tm_00bbb_odBoxOk 1
      ⟨244, 245, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_100 :
    b6tm_00bbb_odBoxOk 1
      ⟨245, 246, 32, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_101 :
    b6tm_00bbb_odBoxOk 1
      ⟨246, 247, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_102 :
    b6tm_00bbb_odBoxOk 1
      ⟨247, 248, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_103 :
    b6tm_00bbb_odBoxOk 1
      ⟨248, 249, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_104 :
    b6tm_00bbb_odBoxOk 1
      ⟨249, 250, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_105 :
    b6tm_00bbb_odBoxOk 1
      ⟨250, 251, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_106 :
    b6tm_00bbb_odBoxOk 1
      ⟨251, 252, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_107 :
    b6tm_00bbb_odBoxOk 1
      ⟨252, 253, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_108 :
    b6tm_00bbb_odBoxOk 1
      ⟨253, 254, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_109 :
    b6tm_00bbb_odBoxOk 1
      ⟨254, 255, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_110 :
    b6tm_00bbb_odBoxOk 1
      ⟨255, 256, 32, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_111 :
    b6tm_00bbb_odBoxOk 1
      ⟨256, 257, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_112 :
    b6tm_00bbb_odBoxOk 1
      ⟨257, 258, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_113 :
    b6tm_00bbb_odBoxOk 1
      ⟨258, 259, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_114 :
    b6tm_00bbb_odBoxOk 1
      ⟨259, 260, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_115 :
    b6tm_00bbb_odBoxOk 1
      ⟨260, 261, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_116 :
    b6tm_00bbb_odBoxOk 1
      ⟨261, 262, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_117 :
    b6tm_00bbb_odBoxOk 1
      ⟨262, 263, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_118 :
    b6tm_00bbb_odBoxOk 1
      ⟨263, 264, 32, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_119 :
    b6tm_00bbb_odBoxOk 1
      ⟨264, 265, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_120 :
    b6tm_00bbb_odBoxOk 1
      ⟨265, 266, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_121 :
    b6tm_00bbb_odBoxOk 1
      ⟨266, 267, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_122 :
    b6tm_00bbb_odBoxOk 1
      ⟨267, 268, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_123 :
    b6tm_00bbb_odBoxOk 1
      ⟨268, 269, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_124 :
    b6tm_00bbb_odBoxOk 1
      ⟨269, 270, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_125 :
    b6tm_00bbb_odBoxOk 1
      ⟨270, 271, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_126 :
    b6tm_00bbb_odBoxOk 1
      ⟨271, 272, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_127 :
    b6tm_00bbb_odBoxOk 1
      ⟨272, 273, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_128 :
    b6tm_00bbb_odBoxOk 1
      ⟨273, 274, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_129 :
    b6tm_00bbb_odBoxOk 1
      ⟨274, 275, 32, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_130 :
    b6tm_00bbb_odBoxOk 1
      ⟨275, 276, 32, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_131 :
    b6tm_00bbb_odBoxOk 1
      ⟨276, 277, 32, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_132 :
    b6tm_00bbb_odBoxOk 1
      ⟨277, 278, 32, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_133 :
    b6tm_00bbb_odBoxOk 1
      ⟨278, 279, 32, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_134 :
    b6tm_00bbb_odBoxOk 1
      ⟨558, 559, 64, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_135 :
    b6tm_00bbb_odBoxOk 1
      ⟨559, 560, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_136 :
    b6tm_00bbb_odBoxOk 1
      ⟨560, 561, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_137 :
    b6tm_00bbb_odBoxOk 1
      ⟨561, 562, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_138 :
    b6tm_00bbb_odBoxOk 1
      ⟨562, 563, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_139 :
    b6tm_00bbb_odBoxOk 1
      ⟨563, 564, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_140 :
    b6tm_00bbb_odBoxOk 1
      ⟨564, 565, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_141 :
    b6tm_00bbb_odBoxOk 1
      ⟨565, 566, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_142 :
    b6tm_00bbb_odBoxOk 1
      ⟨566, 567, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_143 :
    b6tm_00bbb_odBoxOk 1
      ⟨567, 568, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_144 :
    b6tm_00bbb_odBoxOk 1
      ⟨568, 569, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_145 :
    b6tm_00bbb_odBoxOk 1
      ⟨569, 570, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_146 :
    b6tm_00bbb_odBoxOk 1
      ⟨570, 571, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_147 :
    b6tm_00bbb_odBoxOk 1
      ⟨571, 572, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_148 :
    b6tm_00bbb_odBoxOk 1
      ⟨572, 573, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_149 :
    b6tm_00bbb_odBoxOk 1
      ⟨573, 574, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_150 :
    b6tm_00bbb_odBoxOk 1
      ⟨574, 575, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_151 :
    b6tm_00bbb_odBoxOk 1
      ⟨575, 576, 64, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_152 :
    b6tm_00bbb_odBoxOk 1
      ⟨576, 577, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_153 :
    b6tm_00bbb_odBoxOk 1
      ⟨577, 578, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_154 :
    b6tm_00bbb_odBoxOk 1
      ⟨578, 579, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_155 :
    b6tm_00bbb_odBoxOk 1
      ⟨579, 580, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_156 :
    b6tm_00bbb_odBoxOk 1
      ⟨580, 581, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_157 :
    b6tm_00bbb_odBoxOk 1
      ⟨581, 582, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_158 :
    b6tm_00bbb_odBoxOk 1
      ⟨582, 583, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_159 :
    b6tm_00bbb_odBoxOk 1
      ⟨583, 584, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_160 :
    b6tm_00bbb_odBoxOk 1
      ⟨584, 585, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_161 :
    b6tm_00bbb_odBoxOk 1
      ⟨585, 586, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_162 :
    b6tm_00bbb_odBoxOk 1
      ⟨586, 587, 64, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_163 :
    b6tm_00bbb_odBoxOk 1
      ⟨1174, 1175, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_164 :
    b6tm_00bbb_odBoxOk 1
      ⟨1175, 1176, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_165 :
    b6tm_00bbb_odBoxOk 1
      ⟨1176, 1177, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_166 :
    b6tm_00bbb_odBoxOk 1
      ⟨1177, 1178, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_167 :
    b6tm_00bbb_odBoxOk 1
      ⟨1178, 1179, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_168 :
    b6tm_00bbb_odBoxOk 1
      ⟨1179, 1180, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_169 :
    b6tm_00bbb_odBoxOk 1
      ⟨1180, 1181, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_170 :
    b6tm_00bbb_odBoxOk 1
      ⟨1181, 1182, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_171 :
    b6tm_00bbb_odBoxOk 1
      ⟨1182, 1183, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_172 :
    b6tm_00bbb_odBoxOk 1
      ⟨1183, 1184, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_173 :
    b6tm_00bbb_odBoxOk 1
      ⟨1184, 1185, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_174 :
    b6tm_00bbb_odBoxOk 1
      ⟨1185, 1186, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_175 :
    b6tm_00bbb_odBoxOk 1
      ⟨1186, 1187, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_176 :
    b6tm_00bbb_odBoxOk 1
      ⟨1187, 1188, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_177 :
    b6tm_00bbb_odBoxOk 1
      ⟨1188, 1189, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_178 :
    b6tm_00bbb_odBoxOk 1
      ⟨1189, 1190, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_179 :
    b6tm_00bbb_odBoxOk 1
      ⟨1190, 1191, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_180 :
    b6tm_00bbb_odBoxOk 1
      ⟨1191, 1192, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_181 :
    b6tm_00bbb_odBoxOk 1
      ⟨1192, 1193, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_182 :
    b6tm_00bbb_odBoxOk 1
      ⟨1193, 1194, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_183 :
    b6tm_00bbb_odBoxOk 1
      ⟨1194, 1195, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_184 :
    b6tm_00bbb_odBoxOk 1
      ⟨1195, 1196, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_185 :
    b6tm_00bbb_odBoxOk 1
      ⟨1196, 1197, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_186 :
    b6tm_00bbb_odBoxOk 1
      ⟨1197, 1198, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_187 :
    b6tm_00bbb_odBoxOk 1
      ⟨1198, 1199, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_188 :
    b6tm_00bbb_odBoxOk 1
      ⟨1199, 1200, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_189 :
    b6tm_00bbb_odBoxOk 1
      ⟨1200, 1201, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_190 :
    b6tm_00bbb_odBoxOk 1
      ⟨1201, 1202, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_191 :
    b6tm_00bbb_odBoxOk 1
      ⟨1202, 1203, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_192 :
    b6tm_00bbb_odBoxOk 1
      ⟨1203, 1204, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_193 :
    b6tm_00bbb_odBoxOk 1
      ⟨1204, 1205, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_194 :
    b6tm_00bbb_odBoxOk 1
      ⟨1205, 1206, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_195 :
    b6tm_00bbb_odBoxOk 1
      ⟨603, 604, 64, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_196 :
    b6tm_00bbb_odBoxOk 1
      ⟨604, 605, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_197 :
    b6tm_00bbb_odBoxOk 1
      ⟨605, 606, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_198 :
    b6tm_00bbb_odBoxOk 1
      ⟨606, 607, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_199 :
    b6tm_00bbb_odBoxOk 1
      ⟨607, 608, 64, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_200 :
    b6tm_00bbb_odBoxOk 1
      ⟨608, 609, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_201 :
    b6tm_00bbb_odBoxOk 1
      ⟨609, 610, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_202 :
    b6tm_00bbb_odBoxOk 1
      ⟨610, 611, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_203 :
    b6tm_00bbb_odBoxOk 1
      ⟨611, 612, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_204 :
    b6tm_00bbb_odBoxOk 1
      ⟨612, 613, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_205 :
    b6tm_00bbb_odBoxOk 1
      ⟨613, 614, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_206 :
    b6tm_00bbb_odBoxOk 1
      ⟨614, 615, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_207 :
    b6tm_00bbb_odBoxOk 1
      ⟨615, 616, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_208 :
    b6tm_00bbb_odBoxOk 1
      ⟨616, 617, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_209 :
    b6tm_00bbb_odBoxOk 1
      ⟨617, 618, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_210 :
    b6tm_00bbb_odBoxOk 1
      ⟨618, 619, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_211 :
    b6tm_00bbb_odBoxOk 1
      ⟨619, 620, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_212 :
    b6tm_00bbb_odBoxOk 1
      ⟨620, 621, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_213 :
    b6tm_00bbb_odBoxOk 1
      ⟨621, 622, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_214 :
    b6tm_00bbb_odBoxOk 1
      ⟨622, 623, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_215 :
    b6tm_00bbb_odBoxOk 1
      ⟨623, 624, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_216 :
    b6tm_00bbb_odBoxOk 1
      ⟨624, 625, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_217 :
    b6tm_00bbb_odBoxOk 1
      ⟨625, 626, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_218 :
    b6tm_00bbb_odBoxOk 1
      ⟨626, 627, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_219 :
    b6tm_00bbb_odBoxOk 1
      ⟨627, 628, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_220 :
    b6tm_00bbb_odBoxOk 1
      ⟨628, 629, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_221 :
    b6tm_00bbb_odBoxOk 1
      ⟨629, 630, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_222 :
    b6tm_00bbb_odBoxOk 1
      ⟨630, 631, 64, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_223 :
    b6tm_00bbb_odBoxOk 1
      ⟨631, 633, 64, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_224 :
    b6tm_00bbb_odBoxOk 1
      ⟨633, 635, 64, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_225 :
    b6tm_00bbb_odBoxOk 1
      ⟨635, 637, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_226 :
    b6tm_00bbb_odBoxOk 1
      ⟨637, 639, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_227 :
    b6tm_00bbb_odBoxOk 1
      ⟨639, 641, 64, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_228 :
    b6tm_00bbb_odBoxOk 1
      ⟨641, 643, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_229 :
    b6tm_00bbb_odBoxOk 1
      ⟨643, 645, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_230 :
    b6tm_00bbb_odBoxOk 1
      ⟨645, 647, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_231 :
    b6tm_00bbb_odBoxOk 1
      ⟨647, 649, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_232 :
    b6tm_00bbb_odBoxOk 1
      ⟨649, 651, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_233 :
    b6tm_00bbb_odBoxOk 1
      ⟨651, 653, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_234 :
    b6tm_00bbb_odBoxOk 1
      ⟨653, 655, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_235 :
    b6tm_00bbb_odBoxOk 1
      ⟨655, 657, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_236 :
    b6tm_00bbb_odBoxOk 1
      ⟨657, 659, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_237 :
    b6tm_00bbb_odBoxOk 1
      ⟨659, 661, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_238 :
    b6tm_00bbb_odBoxOk 1
      ⟨661, 663, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_239 :
    b6tm_00bbb_odBoxOk 1
      ⟨663, 665, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_240 :
    b6tm_00bbb_odBoxOk 1
      ⟨665, 667, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_241 :
    b6tm_00bbb_odBoxOk 1
      ⟨667, 669, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_242 :
    b6tm_00bbb_odBoxOk 1
      ⟨669, 671, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_243 :
    b6tm_00bbb_odBoxOk 1
      ⟨671, 673, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_244 :
    b6tm_00bbb_odBoxOk 1
      ⟨673, 675, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_245 :
    b6tm_00bbb_odBoxOk 1
      ⟨675, 677, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_246 :
    b6tm_00bbb_odBoxOk 1
      ⟨677, 679, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_247 :
    b6tm_00bbb_odBoxOk 1
      ⟨679, 681, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_248 :
    b6tm_00bbb_odBoxOk 1
      ⟨681, 683, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_249 :
    b6tm_00bbb_odBoxOk 1
      ⟨683, 685, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_250 :
    b6tm_00bbb_odBoxOk 1
      ⟨685, 687, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_251 :
    b6tm_00bbb_odBoxOk 1
      ⟨687, 689, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_252 :
    b6tm_00bbb_odBoxOk 1
      ⟨689, 691, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_253 :
    b6tm_00bbb_odBoxOk 1
      ⟨691, 693, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_254 :
    b6tm_00bbb_odBoxOk 1
      ⟨693, 695, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_255 :
    b6tm_00bbb_odBoxOk 1
      ⟨695, 697, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_256 :
    b6tm_00bbb_odBoxOk 1
      ⟨697, 699, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_257 :
    b6tm_00bbb_odBoxOk 1
      ⟨699, 703, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_258 :
    b6tm_00bbb_odBoxOk 1
      ⟨703, 707, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_259 :
    b6tm_00bbb_odBoxOk 1
      ⟨707, 711, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_260 :
    b6tm_00bbb_odBoxOk 1
      ⟨711, 715, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_261 :
    b6tm_00bbb_odBoxOk 1
      ⟨715, 719, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_262 :
    b6tm_00bbb_odBoxOk 1
      ⟨719, 723, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_263 :
    b6tm_00bbb_odBoxOk 1
      ⟨723, 727, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_264 :
    b6tm_00bbb_odBoxOk 1
      ⟨727, 731, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_265 :
    b6tm_00bbb_odBoxOk 1
      ⟨731, 735, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_266 :
    b6tm_00bbb_odBoxOk 1
      ⟨735, 739, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_267 :
    b6tm_00bbb_odBoxOk 1
      ⟨739, 743, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_268 :
    b6tm_00bbb_odBoxOk 1
      ⟨743, 747, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_269 :
    b6tm_00bbb_odBoxOk 1
      ⟨747, 751, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_270 :
    b6tm_00bbb_odBoxOk 1
      ⟨751, 755, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_271 :
    b6tm_00bbb_odBoxOk 1
      ⟨755, 759, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_272 :
    b6tm_00bbb_odBoxOk 1
      ⟨759, 763, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_273 :
    b6tm_00bbb_odBoxOk 1
      ⟨763, 767, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_274 :
    b6tm_00bbb_odBoxOk 1
      ⟨767, 771, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_275 :
    b6tm_00bbb_odBoxOk 1
      ⟨771, 775, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_276 :
    b6tm_00bbb_odBoxOk 1
      ⟨775, 779, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_277 :
    b6tm_00bbb_odBoxOk 1
      ⟨779, 783, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_278 :
    b6tm_00bbb_odBoxOk 1
      ⟨783, 787, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_279 :
    b6tm_00bbb_odBoxOk 1
      ⟨787, 791, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_280 :
    b6tm_00bbb_odBoxOk 1
      ⟨791, 795, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_281 :
    b6tm_00bbb_odBoxOk 1
      ⟨795, 799, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_282 :
    b6tm_00bbb_odBoxOk 1
      ⟨799, 803, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_283 :
    b6tm_00bbb_odBoxOk 1
      ⟨803, 807, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_284 :
    b6tm_00bbb_odBoxOk 1
      ⟨807, 811, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_285 :
    b6tm_00bbb_odBoxOk 1
      ⟨811, 815, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_286 :
    b6tm_00bbb_odBoxOk 1
      ⟨815, 819, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_287 :
    b6tm_00bbb_odBoxOk 1
      ⟨819, 823, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_288 :
    b6tm_00bbb_odBoxOk 1
      ⟨823, 827, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_289 :
    b6tm_00bbb_odBoxOk 1
      ⟨827, 831, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_290 :
    b6tm_00bbb_odBoxOk 1
      ⟨831, 835, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_291 :
    b6tm_00bbb_odBoxOk 1
      ⟨835, 839, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_292 :
    b6tm_00bbb_odBoxOk 1
      ⟨839, 843, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_293 :
    b6tm_00bbb_odBoxOk 1
      ⟨843, 847, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_294 :
    b6tm_00bbb_odBoxOk 1
      ⟨847, 851, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_295 :
    b6tm_00bbb_odBoxOk 1
      ⟨851, 855, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_296 :
    b6tm_00bbb_odBoxOk 1
      ⟨855, 863, 64, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_297 :
    b6tm_00bbb_odBoxOk 1
      ⟨863, 871, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_298 :
    b6tm_00bbb_odBoxOk 1
      ⟨871, 879, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_299 :
    b6tm_00bbb_odBoxOk 1
      ⟨879, 887, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_300 :
    b6tm_00bbb_odBoxOk 1
      ⟨887, 895, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_301 :
    b6tm_00bbb_odBoxOk 1
      ⟨895, 903, 64, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_302 :
    b6tm_00bbb_odBoxOk 1
      ⟨903, 911, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_303 :
    b6tm_00bbb_odBoxOk 1
      ⟨911, 919, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_304 :
    b6tm_00bbb_odBoxOk 1
      ⟨919, 927, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_305 :
    b6tm_00bbb_odBoxOk 1
      ⟨927, 935, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_306 :
    b6tm_00bbb_odBoxOk 1
      ⟨935, 943, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_307 :
    b6tm_00bbb_odBoxOk 1
      ⟨943, 951, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_308 :
    b6tm_00bbb_odBoxOk 1
      ⟨951, 959, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_309 :
    b6tm_00bbb_odBoxOk 1
      ⟨959, 967, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_310 :
    b6tm_00bbb_odBoxOk 1
      ⟨967, 975, 64, 45, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_311 :
    b6tm_00bbb_odBoxOk 1
      ⟨975, 983, 64, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_312 :
    b6tm_00bbb_odBoxOk 1
      ⟨983, 991, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_313 :
    b6tm_00bbb_odBoxOk 1
      ⟨991, 999, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_314 :
    b6tm_00bbb_odBoxOk 1
      ⟨999, 1007, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_315 :
    b6tm_00bbb_odBoxOk 1
      ⟨1007, 1015, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_316 :
    b6tm_00bbb_odBoxOk 1
      ⟨1015, 1023, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_317 :
    b6tm_00bbb_odBoxOk 1
      ⟨1023, 1031, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_318 :
    b6tm_00bbb_odBoxOk 1
      ⟨1031, 1039, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_319 :
    b6tm_00bbb_odBoxOk 1
      ⟨1039, 1047, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_320 :
    b6tm_00bbb_odBoxOk 1
      ⟨1047, 1055, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_321 :
    b6tm_00bbb_odBoxOk 1
      ⟨1055, 1063, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_322 :
    b6tm_00bbb_odBoxOk 1
      ⟨1063, 1071, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_323 :
    b6tm_00bbb_odBoxOk 1
      ⟨1071, 1079, 64, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_324 :
    b6tm_00bbb_odBoxOk 1
      ⟨1079, 1087, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_325 :
    b6tm_00bbb_odBoxOk 1
      ⟨1087, 1095, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_326 :
    b6tm_00bbb_odBoxOk 1
      ⟨1095, 1103, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_327 :
    b6tm_00bbb_odBoxOk 1
      ⟨1103, 1111, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_328 :
    b6tm_00bbb_odBoxOk 1
      ⟨1111, 1119, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_329 :
    b6tm_00bbb_odBoxOk 1
      ⟨1119, 1127, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_330 :
    b6tm_00bbb_odBoxOk 1
      ⟨1127, 1135, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_331 :
    b6tm_00bbb_odBoxOk 1
      ⟨1135, 1143, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_332 :
    b6tm_00bbb_odBoxOk 1
      ⟨1143, 1159, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_333 :
    b6tm_00bbb_odBoxOk 1
      ⟨1159, 1175, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_334 :
    b6tm_00bbb_odBoxOk 1
      ⟨1175, 1191, 64, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_335 :
    b6tm_00bbb_odBoxOk 1
      ⟨1191, 1207, 64, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_336 :
    b6tm_00bbb_odBoxOk 1
      ⟨1207, 1223, 64, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_337 :
    b6tm_00bbb_odBoxOk 1
      ⟨1223, 1239, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_338 :
    b6tm_00bbb_odBoxOk 1
      ⟨1239, 1255, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_339 :
    b6tm_00bbb_odBoxOk 1
      ⟨1255, 1271, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_340 :
    b6tm_00bbb_odBoxOk 1
      ⟨1271, 1287, 64, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_341 :
    b6tm_00bbb_odBoxOk 1
      ⟨1287, 1303, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_342 :
    b6tm_00bbb_odBoxOk 1
      ⟨1303, 1319, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_343 :
    b6tm_00bbb_odBoxOk 1
      ⟨1319, 1335, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_344 :
    b6tm_00bbb_odBoxOk 1
      ⟨1335, 1351, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_345 :
    b6tm_00bbb_odBoxOk 1
      ⟨1351, 1367, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_346 :
    b6tm_00bbb_odBoxOk 1
      ⟨1367, 1383, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_347 :
    b6tm_00bbb_odBoxOk 1
      ⟨1383, 1399, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_348 :
    b6tm_00bbb_odBoxOk 1
      ⟨1399, 1415, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_349 :
    b6tm_00bbb_odBoxOk 1
      ⟨1415, 1431, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_350 :
    b6tm_00bbb_odBoxOk 1
      ⟨1431, 1447, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_351 :
    b6tm_00bbb_odBoxOk 1
      ⟨1447, 1463, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_352 :
    b6tm_00bbb_odBoxOk 1
      ⟨1463, 1479, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_353 :
    b6tm_00bbb_odBoxOk 1
      ⟨1479, 1495, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_354 :
    b6tm_00bbb_odBoxOk 1
      ⟨1495, 1511, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_355 :
    b6tm_00bbb_odBoxOk 1
      ⟨1511, 1527, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_356 :
    b6tm_00bbb_odBoxOk 1
      ⟨1527, 1543, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_357 :
    b6tm_00bbb_odBoxOk 1
      ⟨1543, 1559, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_358 :
    b6tm_00bbb_odBoxOk 1
      ⟨1559, 1575, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_359 :
    b6tm_00bbb_odBoxOk 1
      ⟨1575, 1591, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_360 :
    b6tm_00bbb_odBoxOk 1
      ⟨1591, 1623, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_361 :
    b6tm_00bbb_odBoxOk 1
      ⟨1623, 1655, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_362 :
    b6tm_00bbb_odBoxOk 1
      ⟨1655, 1687, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_363 :
    b6tm_00bbb_odBoxOk 1
      ⟨1687, 1719, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_364 :
    b6tm_00bbb_odBoxOk 1
      ⟨1719, 1751, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_365 :
    b6tm_00bbb_odBoxOk 1
      ⟨1751, 1783, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_366 :
    b6tm_00bbb_odBoxOk 1
      ⟨1783, 1815, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_367 :
    b6tm_00bbb_odBoxOk 1
      ⟨1815, 1847, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_368 :
    b6tm_00bbb_odBoxOk 1
      ⟨1847, 1879, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_369 :
    b6tm_00bbb_odBoxOk 1
      ⟨1879, 1911, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_370 :
    b6tm_00bbb_odBoxOk 1
      ⟨1911, 1943, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_371 :
    b6tm_00bbb_odBoxOk 1
      ⟨1943, 1975, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_372 :
    b6tm_00bbb_odBoxOk 1
      ⟨1975, 2007, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_373 :
    b6tm_00bbb_odBoxOk 1
      ⟨2007, 2039, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_374 :
    b6tm_00bbb_odBoxOk 1
      ⟨2039, 2071, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_375 :
    b6tm_00bbb_odBoxOk 1
      ⟨2071, 2103, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_376 :
    b6tm_00bbb_odBoxOk 1
      ⟨2103, 2135, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_377 :
    b6tm_00bbb_odBoxOk 1
      ⟨2135, 2167, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_378 :
    b6tm_00bbb_odBoxOk 1
      ⟨2167, 2199, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_379 :
    b6tm_00bbb_odBoxOk 1
      ⟨2199, 2231, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_380 :
    b6tm_00bbb_odBoxOk 1
      ⟨2231, 2263, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_381 :
    b6tm_00bbb_odBoxOk 1
      ⟨2263, 2295, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_382 :
    b6tm_00bbb_odBoxOk 1
      ⟨2295, 2327, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_383 :
    b6tm_00bbb_odBoxOk 1
      ⟨2327, 2359, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_384 :
    b6tm_00bbb_odBoxOk 1
      ⟨2359, 2391, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_385 :
    b6tm_00bbb_odBoxOk 1
      ⟨2391, 2455, 64, 23, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_386 :
    b6tm_00bbb_odBoxOk 1
      ⟨2455, 2519, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_387 :
    b6tm_00bbb_odBoxOk 1
      ⟨2519, 2583, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_388 :
    b6tm_00bbb_odBoxOk 1
      ⟨2583, 2647, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_389 :
    b6tm_00bbb_odBoxOk 1
      ⟨2647, 2711, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_390 :
    b6tm_00bbb_odBoxOk 1
      ⟨2711, 2775, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_391 :
    b6tm_00bbb_odBoxOk 1
      ⟨2775, 2839, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_392 :
    b6tm_00bbb_odBoxOk 1
      ⟨2839, 2903, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_393 :
    b6tm_00bbb_odBoxOk 1
      ⟨2903, 2967, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_394 :
    b6tm_00bbb_odBoxOk 1
      ⟨2967, 3031, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_395 :
    b6tm_00bbb_odBoxOk 1
      ⟨3031, 3095, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_396 :
    b6tm_00bbb_odBoxOk 1
      ⟨3095, 3159, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_397 :
    b6tm_00bbb_odBoxOk 1
      ⟨3159, 3223, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_398 :
    b6tm_00bbb_odBoxOk 1
      ⟨3223, 3287, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_399 :
    b6tm_00bbb_odBoxOk 1
      ⟨3287, 3351, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_400 :
    b6tm_00bbb_odBoxOk 1
      ⟨3351, 3415, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_401 :
    b6tm_00bbb_odBoxOk 1
      ⟨3415, 3479, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_402 :
    b6tm_00bbb_odBoxOk 1
      ⟨3479, 3543, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_403 :
    b6tm_00bbb_odBoxOk 1
      ⟨3543, 3607, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_404 :
    b6tm_00bbb_odBoxOk 1
      ⟨3607, 3671, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_405 :
    b6tm_00bbb_odBoxOk 1
      ⟨3671, 3735, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_406 :
    b6tm_00bbb_odBoxOk 1
      ⟨3735, 3840, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      84 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      2 1 (b6tm_00bbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_59 <|
  hr
private theorem b6tm_00bbb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      265 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      84 16 (b6tm_00bbb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_119 <|
  hr
private theorem b6tm_00bbb_od1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      1191 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      265 32 (b6tm_00bbb_od1_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_179 <|
  hr
private theorem b6tm_00bbb_od1_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      665 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      1191 128 (b6tm_00bbb_od1_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_239 <|
  hr
private theorem b6tm_00bbb_od1_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      887 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      665 64 (b6tm_00bbb_od1_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_299 <|
  hr
private theorem b6tm_00bbb_od1_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      1591 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      887 64 (b6tm_00bbb_od1_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_359 <|
  hr
private theorem b6tm_00bbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      1591 64 b6tm_00bbb_od1_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od1_406 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tm_00bbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 1
      60 1
      2 1 b6tm_00bbb_od1_boxes = true :=
  b6tm_00bbb_od1_ok_s0 <|
  b6tm_00bbb_od1_ok_s1 <|
  b6tm_00bbb_od1_ok_s2 <|
  b6tm_00bbb_od1_ok_s3 <|
  b6tm_00bbb_od1_ok_s4 <|
  b6tm_00bbb_od1_ok_s5 <|
  b6tm_00bbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
