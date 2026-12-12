/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29abbbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.25625,1.2575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_29abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_29abbb_od3_0 :
    m7a_29abbb_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_1 :
    m7a_29abbb_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_2 :
    m7a_29abbb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_3 :
    m7a_29abbb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_4 :
    m7a_29abbb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_5 :
    m7a_29abbb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_6 :
    m7a_29abbb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_7 :
    m7a_29abbb_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_8 :
    m7a_29abbb_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_9 :
    m7a_29abbb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_10 :
    m7a_29abbb_odBoxOk 3
      ⟨141, 142, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_11 :
    m7a_29abbb_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_12 :
    m7a_29abbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_13 :
    m7a_29abbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_14 :
    m7a_29abbb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_15 :
    m7a_29abbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_16 :
    m7a_29abbb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_17 :
    m7a_29abbb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_18 :
    m7a_29abbb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_19 :
    m7a_29abbb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_20 :
    m7a_29abbb_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_21 :
    m7a_29abbb_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_22 :
    m7a_29abbb_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_23 :
    m7a_29abbb_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_24 :
    m7a_29abbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_25 :
    m7a_29abbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_26 :
    m7a_29abbb_odBoxOk 3
      ⟨150, 151, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_27 :
    m7a_29abbb_odBoxOk 3
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_28 :
    m7a_29abbb_odBoxOk 3
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_29 :
    m7a_29abbb_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_30 :
    m7a_29abbb_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_31 :
    m7a_29abbb_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_32 :
    m7a_29abbb_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_33 :
    m7a_29abbb_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_34 :
    m7a_29abbb_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_35 :
    m7a_29abbb_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_36 :
    m7a_29abbb_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_37 :
    m7a_29abbb_odBoxOk 3
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_38 :
    m7a_29abbb_odBoxOk 3
      ⟨81, 82, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_39 :
    m7a_29abbb_odBoxOk 3
      ⟨82, 83, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_40 :
    m7a_29abbb_odBoxOk 3
      ⟨83, 84, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_41 :
    m7a_29abbb_odBoxOk 3
      ⟨84, 85, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_42 :
    m7a_29abbb_odBoxOk 3
      ⟨85, 86, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_43 :
    m7a_29abbb_odBoxOk 3
      ⟨86, 87, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_44 :
    m7a_29abbb_odBoxOk 3
      ⟨87, 88, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_45 :
    m7a_29abbb_odBoxOk 3
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_46 :
    m7a_29abbb_odBoxOk 3
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_47 :
    m7a_29abbb_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_48 :
    m7a_29abbb_odBoxOk 3
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_49 :
    m7a_29abbb_odBoxOk 3
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_50 :
    m7a_29abbb_odBoxOk 3
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_51 :
    m7a_29abbb_odBoxOk 3
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_52 :
    m7a_29abbb_odBoxOk 3
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_53 :
    m7a_29abbb_odBoxOk 3
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_54 :
    m7a_29abbb_odBoxOk 3
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_55 :
    m7a_29abbb_odBoxOk 3
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_56 :
    m7a_29abbb_odBoxOk 3
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_57 :
    m7a_29abbb_odBoxOk 3
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_58 :
    m7a_29abbb_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_59 :
    m7a_29abbb_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_60 :
    m7a_29abbb_odBoxOk 3
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_61 :
    m7a_29abbb_odBoxOk 3
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_62 :
    m7a_29abbb_odBoxOk 3
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_63 :
    m7a_29abbb_odBoxOk 3
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_64 :
    m7a_29abbb_odBoxOk 3
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_65 :
    m7a_29abbb_odBoxOk 3
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_66 :
    m7a_29abbb_odBoxOk 3
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_67 :
    m7a_29abbb_odBoxOk 3
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_68 :
    m7a_29abbb_odBoxOk 3
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_69 :
    m7a_29abbb_odBoxOk 3
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_70 :
    m7a_29abbb_odBoxOk 3
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_71 :
    m7a_29abbb_odBoxOk 3
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_72 :
    m7a_29abbb_odBoxOk 3
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_73 :
    m7a_29abbb_odBoxOk 3
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_74 :
    m7a_29abbb_odBoxOk 3
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_75 :
    m7a_29abbb_odBoxOk 3
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_76 :
    m7a_29abbb_odBoxOk 3
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_77 :
    m7a_29abbb_odBoxOk 3
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_78 :
    m7a_29abbb_odBoxOk 3
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_79 :
    m7a_29abbb_odBoxOk 3
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_80 :
    m7a_29abbb_odBoxOk 3
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_81 :
    m7a_29abbb_odBoxOk 3
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_82 :
    m7a_29abbb_odBoxOk 3
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_83 :
    m7a_29abbb_odBoxOk 3
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_84 :
    m7a_29abbb_odBoxOk 3
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_85 :
    m7a_29abbb_odBoxOk 3
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_86 :
    m7a_29abbb_odBoxOk 3
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_87 :
    m7a_29abbb_odBoxOk 3
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_88 :
    m7a_29abbb_odBoxOk 3
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_89 :
    m7a_29abbb_odBoxOk 3
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_90 :
    m7a_29abbb_odBoxOk 3
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_91 :
    m7a_29abbb_odBoxOk 3
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_92 :
    m7a_29abbb_odBoxOk 3
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_93 :
    m7a_29abbb_odBoxOk 3
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_94 :
    m7a_29abbb_odBoxOk 3
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_95 :
    m7a_29abbb_odBoxOk 3
      ⟨69, 70, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_96 :
    m7a_29abbb_odBoxOk 3
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_97 :
    m7a_29abbb_odBoxOk 3
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_98 :
    m7a_29abbb_odBoxOk 3
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_99 :
    m7a_29abbb_odBoxOk 3
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_100 :
    m7a_29abbb_odBoxOk 3
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_101 :
    m7a_29abbb_odBoxOk 3
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_102 :
    m7a_29abbb_odBoxOk 3
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_103 :
    m7a_29abbb_odBoxOk 3
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_104 :
    m7a_29abbb_odBoxOk 3
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_105 :
    m7a_29abbb_odBoxOk 3
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_106 :
    m7a_29abbb_odBoxOk 3
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_107 :
    m7a_29abbb_odBoxOk 3
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_108 :
    m7a_29abbb_odBoxOk 3
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_109 :
    m7a_29abbb_odBoxOk 3
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_110 :
    m7a_29abbb_odBoxOk 3
      ⟨42, 43, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_111 :
    m7a_29abbb_odBoxOk 3
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_112 :
    m7a_29abbb_odBoxOk 3
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_113 :
    m7a_29abbb_odBoxOk 3
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_114 :
    m7a_29abbb_odBoxOk 3
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_115 :
    m7a_29abbb_odBoxOk 3
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_116 :
    m7a_29abbb_odBoxOk 3
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_117 :
    m7a_29abbb_odBoxOk 3
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_118 :
    m7a_29abbb_odBoxOk 3
      ⟨50, 51, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_119 :
    m7a_29abbb_odBoxOk 3
      ⟨51, 52, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_120 :
    m7a_29abbb_odBoxOk 3
      ⟨52, 53, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_121 :
    m7a_29abbb_odBoxOk 3
      ⟨53, 54, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_122 :
    m7a_29abbb_odBoxOk 3
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_123 :
    m7a_29abbb_odBoxOk 3
      ⟨55, 57, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_124 :
    m7a_29abbb_odBoxOk 3
      ⟨57, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_125 :
    m7a_29abbb_odBoxOk 3
      ⟨59, 61, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_126 :
    m7a_29abbb_odBoxOk 3
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_127 :
    m7a_29abbb_odBoxOk 3
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_128 :
    m7a_29abbb_odBoxOk 3
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_129 :
    m7a_29abbb_odBoxOk 3
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_130 :
    m7a_29abbb_odBoxOk 3
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_131 :
    m7a_29abbb_odBoxOk 3
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_132 :
    m7a_29abbb_odBoxOk 3
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_133 :
    m7a_29abbb_odBoxOk 3
      ⟨75, 77, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_134 :
    m7a_29abbb_odBoxOk 3
      ⟨77, 79, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_135 :
    m7a_29abbb_odBoxOk 3
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_136 :
    m7a_29abbb_odBoxOk 3
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_137 :
    m7a_29abbb_odBoxOk 3
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_138 :
    m7a_29abbb_odBoxOk 3
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_139 :
    m7a_29abbb_odBoxOk 3
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_140 :
    m7a_29abbb_odBoxOk 3
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_141 :
    m7a_29abbb_odBoxOk 3
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_142 :
    m7a_29abbb_odBoxOk 3
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_143 :
    m7a_29abbb_odBoxOk 3
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_144 :
    m7a_29abbb_odBoxOk 3
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_145 :
    m7a_29abbb_odBoxOk 3
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_146 :
    m7a_29abbb_odBoxOk 3
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_147 :
    m7a_29abbb_odBoxOk 3
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_148 :
    m7a_29abbb_odBoxOk 3
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_149 :
    m7a_29abbb_odBoxOk 3
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_150 :
    m7a_29abbb_odBoxOk 3
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_151 :
    m7a_29abbb_odBoxOk 3
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_152 :
    m7a_29abbb_odBoxOk 3
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_153 :
    m7a_29abbb_odBoxOk 3
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_154 :
    m7a_29abbb_odBoxOk 3
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_155 :
    m7a_29abbb_odBoxOk 3
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      103 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      4 1 (m7a_29abbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_59 <|
  hr
private theorem m7a_29abbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      52 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      103 16 (m7a_29abbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_119 <|
  hr
private theorem m7a_29abbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      52 4 m7a_29abbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abbb_od3_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_29abbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abbb_pPos m7a_29abbb_pNeg m7a_29abbb_pPosCol m7a_29abbb_pNegCol
      4117 4120 10050 10060 8000 3
      48 1
      4 1 m7a_29abbb_od3_boxes = true :=
  m7a_29abbb_od3_ok_s0 <|
  m7a_29abbb_od3_ok_s1 <|
  m7a_29abbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
