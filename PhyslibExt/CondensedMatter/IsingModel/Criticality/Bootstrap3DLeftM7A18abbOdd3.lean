/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.20125,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18abb_od3_0 :
    m7a_18abb_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_1 :
    m7a_18abb_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_2 :
    m7a_18abb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_3 :
    m7a_18abb_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_4 :
    m7a_18abb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_5 :
    m7a_18abb_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_6 :
    m7a_18abb_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_7 :
    m7a_18abb_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_8 :
    m7a_18abb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_9 :
    m7a_18abb_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_10 :
    m7a_18abb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_11 :
    m7a_18abb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_12 :
    m7a_18abb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_13 :
    m7a_18abb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_14 :
    m7a_18abb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_15 :
    m7a_18abb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_16 :
    m7a_18abb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_17 :
    m7a_18abb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_18 :
    m7a_18abb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_19 :
    m7a_18abb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_20 :
    m7a_18abb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_21 :
    m7a_18abb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_22 :
    m7a_18abb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_23 :
    m7a_18abb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_24 :
    m7a_18abb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_25 :
    m7a_18abb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_26 :
    m7a_18abb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_27 :
    m7a_18abb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_28 :
    m7a_18abb_odBoxOk 3
      ⟨295, 296, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_29 :
    m7a_18abb_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_30 :
    m7a_18abb_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_31 :
    m7a_18abb_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_32 :
    m7a_18abb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_33 :
    m7a_18abb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_34 :
    m7a_18abb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_35 :
    m7a_18abb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_36 :
    m7a_18abb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_37 :
    m7a_18abb_odBoxOk 3
      ⟨152, 153, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_38 :
    m7a_18abb_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_39 :
    m7a_18abb_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_40 :
    m7a_18abb_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_41 :
    m7a_18abb_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_42 :
    m7a_18abb_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_43 :
    m7a_18abb_odBoxOk 3
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_44 :
    m7a_18abb_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_45 :
    m7a_18abb_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_46 :
    m7a_18abb_odBoxOk 3
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_47 :
    m7a_18abb_odBoxOk 3
      ⟨162, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_48 :
    m7a_18abb_odBoxOk 3
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_49 :
    m7a_18abb_odBoxOk 3
      ⟨82, 83, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_50 :
    m7a_18abb_odBoxOk 3
      ⟨83, 84, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_51 :
    m7a_18abb_odBoxOk 3
      ⟨84, 85, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_52 :
    m7a_18abb_odBoxOk 3
      ⟨85, 86, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_53 :
    m7a_18abb_odBoxOk 3
      ⟨86, 87, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_54 :
    m7a_18abb_odBoxOk 3
      ⟨87, 88, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_55 :
    m7a_18abb_odBoxOk 3
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_56 :
    m7a_18abb_odBoxOk 3
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_57 :
    m7a_18abb_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_58 :
    m7a_18abb_odBoxOk 3
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_59 :
    m7a_18abb_odBoxOk 3
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_60 :
    m7a_18abb_odBoxOk 3
      ⟨93, 94, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_61 :
    m7a_18abb_odBoxOk 3
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_62 :
    m7a_18abb_odBoxOk 3
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_63 :
    m7a_18abb_odBoxOk 3
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_64 :
    m7a_18abb_odBoxOk 3
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_65 :
    m7a_18abb_odBoxOk 3
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_66 :
    m7a_18abb_odBoxOk 3
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_67 :
    m7a_18abb_odBoxOk 3
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_68 :
    m7a_18abb_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_69 :
    m7a_18abb_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_70 :
    m7a_18abb_odBoxOk 3
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_71 :
    m7a_18abb_odBoxOk 3
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_72 :
    m7a_18abb_odBoxOk 3
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_73 :
    m7a_18abb_odBoxOk 3
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_74 :
    m7a_18abb_odBoxOk 3
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_75 :
    m7a_18abb_odBoxOk 3
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_76 :
    m7a_18abb_odBoxOk 3
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_77 :
    m7a_18abb_odBoxOk 3
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_78 :
    m7a_18abb_odBoxOk 3
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_79 :
    m7a_18abb_odBoxOk 3
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_80 :
    m7a_18abb_odBoxOk 3
      ⟨113, 114, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_81 :
    m7a_18abb_odBoxOk 3
      ⟨114, 115, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_82 :
    m7a_18abb_odBoxOk 3
      ⟨115, 116, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_83 :
    m7a_18abb_odBoxOk 3
      ⟨116, 117, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_84 :
    m7a_18abb_odBoxOk 3
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_85 :
    m7a_18abb_odBoxOk 3
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_86 :
    m7a_18abb_odBoxOk 3
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_87 :
    m7a_18abb_odBoxOk 3
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_88 :
    m7a_18abb_odBoxOk 3
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_89 :
    m7a_18abb_odBoxOk 3
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_90 :
    m7a_18abb_odBoxOk 3
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_91 :
    m7a_18abb_odBoxOk 3
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_92 :
    m7a_18abb_odBoxOk 3
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_93 :
    m7a_18abb_odBoxOk 3
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_94 :
    m7a_18abb_odBoxOk 3
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_95 :
    m7a_18abb_odBoxOk 3
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_96 :
    m7a_18abb_odBoxOk 3
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_97 :
    m7a_18abb_odBoxOk 3
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_98 :
    m7a_18abb_odBoxOk 3
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_99 :
    m7a_18abb_odBoxOk 3
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_100 :
    m7a_18abb_odBoxOk 3
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_101 :
    m7a_18abb_odBoxOk 3
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_102 :
    m7a_18abb_odBoxOk 3
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_103 :
    m7a_18abb_odBoxOk 3
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_104 :
    m7a_18abb_odBoxOk 3
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_105 :
    m7a_18abb_odBoxOk 3
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_106 :
    m7a_18abb_odBoxOk 3
      ⟨139, 141, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_107 :
    m7a_18abb_odBoxOk 3
      ⟨141, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_108 :
    m7a_18abb_odBoxOk 3
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_109 :
    m7a_18abb_odBoxOk 3
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_110 :
    m7a_18abb_odBoxOk 3
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_111 :
    m7a_18abb_odBoxOk 3
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_112 :
    m7a_18abb_odBoxOk 3
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_113 :
    m7a_18abb_odBoxOk 3
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_114 :
    m7a_18abb_odBoxOk 3
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_115 :
    m7a_18abb_odBoxOk 3
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_116 :
    m7a_18abb_odBoxOk 3
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_117 :
    m7a_18abb_odBoxOk 3
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_118 :
    m7a_18abb_odBoxOk 3
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_119 :
    m7a_18abb_odBoxOk 3
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_120 :
    m7a_18abb_odBoxOk 3
      ⟨167, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_121 :
    m7a_18abb_odBoxOk 3
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_122 :
    m7a_18abb_odBoxOk 3
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_123 :
    m7a_18abb_odBoxOk 3
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_124 :
    m7a_18abb_odBoxOk 3
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_125 :
    m7a_18abb_odBoxOk 3
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_126 :
    m7a_18abb_odBoxOk 3
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_127 :
    m7a_18abb_odBoxOk 3
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_128 :
    m7a_18abb_odBoxOk 3
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_129 :
    m7a_18abb_odBoxOk 3
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_130 :
    m7a_18abb_odBoxOk 3
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_131 :
    m7a_18abb_odBoxOk 3
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_132 :
    m7a_18abb_odBoxOk 3
      ⟨215, 223, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_133 :
    m7a_18abb_odBoxOk 3
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_134 :
    m7a_18abb_odBoxOk 3
      ⟨231, 239, 16, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_135 :
    m7a_18abb_odBoxOk 3
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_136 :
    m7a_18abb_odBoxOk 3
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_137 :
    m7a_18abb_odBoxOk 3
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_138 :
    m7a_18abb_odBoxOk 3
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_139 :
    m7a_18abb_odBoxOk 3
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_140 :
    m7a_18abb_odBoxOk 3
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_141 :
    m7a_18abb_odBoxOk 3
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_142 :
    m7a_18abb_odBoxOk 3
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_143 :
    m7a_18abb_odBoxOk 3
      ⟨303, 311, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_144 :
    m7a_18abb_odBoxOk 3
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_145 :
    m7a_18abb_odBoxOk 3
      ⟨319, 335, 16, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_146 :
    m7a_18abb_odBoxOk 3
      ⟨335, 351, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_147 :
    m7a_18abb_odBoxOk 3
      ⟨351, 367, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_148 :
    m7a_18abb_odBoxOk 3
      ⟨367, 383, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_149 :
    m7a_18abb_odBoxOk 3
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_150 :
    m7a_18abb_odBoxOk 3
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_151 :
    m7a_18abb_odBoxOk 3
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_152 :
    m7a_18abb_odBoxOk 3
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_153 :
    m7a_18abb_odBoxOk 3
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_154 :
    m7a_18abb_odBoxOk 3
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_155 :
    m7a_18abb_odBoxOk 3
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_156 :
    m7a_18abb_odBoxOk 3
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_157 :
    m7a_18abb_odBoxOk 3
      ⟨511, 543, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_158 :
    m7a_18abb_odBoxOk 3
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_159 :
    m7a_18abb_odBoxOk 3
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_160 :
    m7a_18abb_odBoxOk 3
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_161 :
    m7a_18abb_odBoxOk 3
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_162 :
    m7a_18abb_odBoxOk 3
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_163 :
    m7a_18abb_odBoxOk 3
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_164 :
    m7a_18abb_odBoxOk 3
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      93 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      4 1 (m7a_18abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_59 <|
  hr
private theorem m7a_18abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      167 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      93 16 (m7a_18abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_119 <|
  hr
private theorem m7a_18abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      167 16 m7a_18abb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od3_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 3
      48 1
      4 1 m7a_18abb_od3_boxes = true :=
  m7a_18abb_od3_ok_s0 <|
  m7a_18abb_od3_ok_s1 <|
  m7a_18abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
