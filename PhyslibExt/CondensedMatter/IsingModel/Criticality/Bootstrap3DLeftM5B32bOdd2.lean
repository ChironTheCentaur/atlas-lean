/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B32bCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.3125,1.315]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5b_32b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_32b_od2_0 :
    m5b_32b_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_1 :
    m5b_32b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_2 :
    m5b_32b_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_3 :
    m5b_32b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_4 :
    m5b_32b_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_5 :
    m5b_32b_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_6 :
    m5b_32b_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_7 :
    m5b_32b_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_8 :
    m5b_32b_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_9 :
    m5b_32b_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_10 :
    m5b_32b_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_11 :
    m5b_32b_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_12 :
    m5b_32b_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_13 :
    m5b_32b_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_14 :
    m5b_32b_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_15 :
    m5b_32b_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_16 :
    m5b_32b_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_17 :
    m5b_32b_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_18 :
    m5b_32b_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_19 :
    m5b_32b_odBoxOk 2
      ⟨123, 124, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_20 :
    m5b_32b_odBoxOk 2
      ⟨124, 125, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_21 :
    m5b_32b_odBoxOk 2
      ⟨125, 126, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_22 :
    m5b_32b_odBoxOk 2
      ⟨126, 127, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_23 :
    m5b_32b_odBoxOk 2
      ⟨127, 128, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_24 :
    m5b_32b_odBoxOk 2
      ⟨128, 129, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_25 :
    m5b_32b_odBoxOk 2
      ⟨129, 130, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_26 :
    m5b_32b_odBoxOk 2
      ⟨130, 131, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_27 :
    m5b_32b_odBoxOk 2
      ⟨131, 132, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_28 :
    m5b_32b_odBoxOk 2
      ⟨132, 133, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_29 :
    m5b_32b_odBoxOk 2
      ⟨133, 134, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_30 :
    m5b_32b_odBoxOk 2
      ⟨134, 135, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_31 :
    m5b_32b_odBoxOk 2
      ⟨270, 271, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_32 :
    m5b_32b_odBoxOk 2
      ⟨271, 272, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_33 :
    m5b_32b_odBoxOk 2
      ⟨272, 273, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_34 :
    m5b_32b_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_35 :
    m5b_32b_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_36 :
    m5b_32b_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_37 :
    m5b_32b_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_38 :
    m5b_32b_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_39 :
    m5b_32b_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_40 :
    m5b_32b_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_41 :
    m5b_32b_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_42 :
    m5b_32b_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_43 :
    m5b_32b_odBoxOk 2
      ⟨282, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_44 :
    m5b_32b_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_45 :
    m5b_32b_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_46 :
    m5b_32b_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_47 :
    m5b_32b_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_48 :
    m5b_32b_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_49 :
    m5b_32b_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_50 :
    m5b_32b_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_51 :
    m5b_32b_odBoxOk 2
      ⟨145, 146, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_52 :
    m5b_32b_odBoxOk 2
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_53 :
    m5b_32b_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_54 :
    m5b_32b_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_55 :
    m5b_32b_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_56 :
    m5b_32b_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_57 :
    m5b_32b_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_58 :
    m5b_32b_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_59 :
    m5b_32b_odBoxOk 2
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_60 :
    m5b_32b_odBoxOk 2
      ⟨77, 78, 16, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_61 :
    m5b_32b_odBoxOk 2
      ⟨78, 79, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_62 :
    m5b_32b_odBoxOk 2
      ⟨79, 80, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_63 :
    m5b_32b_odBoxOk 2
      ⟨80, 81, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_64 :
    m5b_32b_odBoxOk 2
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_65 :
    m5b_32b_odBoxOk 2
      ⟨82, 83, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_66 :
    m5b_32b_odBoxOk 2
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_67 :
    m5b_32b_odBoxOk 2
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_68 :
    m5b_32b_odBoxOk 2
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_69 :
    m5b_32b_odBoxOk 2
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_70 :
    m5b_32b_odBoxOk 2
      ⟨87, 88, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_71 :
    m5b_32b_odBoxOk 2
      ⟨44, 45, 8, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_72 :
    m5b_32b_odBoxOk 2
      ⟨45, 46, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_73 :
    m5b_32b_odBoxOk 2
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_74 :
    m5b_32b_odBoxOk 2
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_75 :
    m5b_32b_odBoxOk 2
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_76 :
    m5b_32b_odBoxOk 2
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_77 :
    m5b_32b_odBoxOk 2
      ⟨50, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_78 :
    m5b_32b_odBoxOk 2
      ⟨51, 52, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_79 :
    m5b_32b_odBoxOk 2
      ⟨52, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_80 :
    m5b_32b_odBoxOk 2
      ⟨53, 54, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_81 :
    m5b_32b_odBoxOk 2
      ⟨54, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_82 :
    m5b_32b_odBoxOk 2
      ⟨55, 56, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_83 :
    m5b_32b_odBoxOk 2
      ⟨56, 57, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_84 :
    m5b_32b_odBoxOk 2
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_85 :
    m5b_32b_odBoxOk 2
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_86 :
    m5b_32b_odBoxOk 2
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_87 :
    m5b_32b_odBoxOk 2
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_88 :
    m5b_32b_odBoxOk 2
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_89 :
    m5b_32b_odBoxOk 2
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_90 :
    m5b_32b_odBoxOk 2
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_91 :
    m5b_32b_odBoxOk 2
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_92 :
    m5b_32b_odBoxOk 2
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_93 :
    m5b_32b_odBoxOk 2
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_94 :
    m5b_32b_odBoxOk 2
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_95 :
    m5b_32b_odBoxOk 2
      ⟨68, 69, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_96 :
    m5b_32b_odBoxOk 2
      ⟨69, 70, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_97 :
    m5b_32b_odBoxOk 2
      ⟨70, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_98 :
    m5b_32b_odBoxOk 2
      ⟨71, 73, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_99 :
    m5b_32b_odBoxOk 2
      ⟨73, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_100 :
    m5b_32b_odBoxOk 2
      ⟨75, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_101 :
    m5b_32b_odBoxOk 2
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_102 :
    m5b_32b_odBoxOk 2
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_103 :
    m5b_32b_odBoxOk 2
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_104 :
    m5b_32b_odBoxOk 2
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_105 :
    m5b_32b_odBoxOk 2
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_106 :
    m5b_32b_odBoxOk 2
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_107 :
    m5b_32b_odBoxOk 2
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_108 :
    m5b_32b_odBoxOk 2
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_109 :
    m5b_32b_odBoxOk 2
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_110 :
    m5b_32b_odBoxOk 2
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_111 :
    m5b_32b_odBoxOk 2
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_112 :
    m5b_32b_odBoxOk 2
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_113 :
    m5b_32b_odBoxOk 2
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_114 :
    m5b_32b_odBoxOk 2
      ⟨103, 107, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_115 :
    m5b_32b_odBoxOk 2
      ⟨107, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_116 :
    m5b_32b_odBoxOk 2
      ⟨111, 115, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_117 :
    m5b_32b_odBoxOk 2
      ⟨115, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_118 :
    m5b_32b_odBoxOk 2
      ⟨119, 123, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_119 :
    m5b_32b_odBoxOk 2
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_120 :
    m5b_32b_odBoxOk 2
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_121 :
    m5b_32b_odBoxOk 2
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_122 :
    m5b_32b_odBoxOk 2
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_123 :
    m5b_32b_odBoxOk 2
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_124 :
    m5b_32b_odBoxOk 2
      ⟨143, 151, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_125 :
    m5b_32b_odBoxOk 2
      ⟨151, 159, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_126 :
    m5b_32b_odBoxOk 2
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_127 :
    m5b_32b_odBoxOk 2
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_128 :
    m5b_32b_odBoxOk 2
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_129 :
    m5b_32b_odBoxOk 2
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_130 :
    m5b_32b_odBoxOk 2
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_131 :
    m5b_32b_odBoxOk 2
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_132 :
    m5b_32b_odBoxOk 2
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_133 :
    m5b_32b_odBoxOk 2
      ⟨215, 231, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_134 :
    m5b_32b_odBoxOk 2
      ⟨231, 247, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_135 :
    m5b_32b_odBoxOk 2
      ⟨247, 263, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_136 :
    m5b_32b_odBoxOk 2
      ⟨263, 279, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_137 :
    m5b_32b_odBoxOk 2
      ⟨279, 295, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_138 :
    m5b_32b_odBoxOk 2
      ⟨295, 311, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_139 :
    m5b_32b_odBoxOk 2
      ⟨311, 327, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_140 :
    m5b_32b_odBoxOk 2
      ⟨327, 343, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_141 :
    m5b_32b_odBoxOk 2
      ⟨343, 359, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_142 :
    m5b_32b_odBoxOk 2
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      154 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      3 1 (m5b_32b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_59 <|
  hr
private theorem m5b_32b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      127 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      154 32 (m5b_32b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_119 <|
  hr
private theorem m5b_32b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      127 8 m5b_32b_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od2_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_32b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 2
      48 1
      3 1 m5b_32b_od2_boxes = true :=
  m5b_32b_od2_ok_s0 <|
  m5b_32b_od2_ok_s1 <|
  m5b_32b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
