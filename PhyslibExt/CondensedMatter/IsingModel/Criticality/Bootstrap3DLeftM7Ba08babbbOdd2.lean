/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbbCore

/-!
# Mixed Odd Chunk 2 for `[0.512375,0.51275]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7ba_08babbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babbb_od2_0 :
    m7ba_08babbb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_1 :
    m7ba_08babbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_2 :
    m7ba_08babbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_3 :
    m7ba_08babbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_4 :
    m7ba_08babbb_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_5 :
    m7ba_08babbb_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_6 :
    m7ba_08babbb_odBoxOk 2
      ⟨109, 110, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_7 :
    m7ba_08babbb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_8 :
    m7ba_08babbb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_9 :
    m7ba_08babbb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_10 :
    m7ba_08babbb_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_11 :
    m7ba_08babbb_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_12 :
    m7ba_08babbb_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_13 :
    m7ba_08babbb_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_14 :
    m7ba_08babbb_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_15 :
    m7ba_08babbb_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_16 :
    m7ba_08babbb_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_17 :
    m7ba_08babbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_18 :
    m7ba_08babbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_19 :
    m7ba_08babbb_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_20 :
    m7ba_08babbb_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_21 :
    m7ba_08babbb_odBoxOk 2
      ⟨123, 124, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_22 :
    m7ba_08babbb_odBoxOk 2
      ⟨124, 125, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_23 :
    m7ba_08babbb_odBoxOk 2
      ⟨125, 126, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_24 :
    m7ba_08babbb_odBoxOk 2
      ⟨126, 127, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_25 :
    m7ba_08babbb_odBoxOk 2
      ⟨127, 128, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_26 :
    m7ba_08babbb_odBoxOk 2
      ⟨128, 129, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_27 :
    m7ba_08babbb_odBoxOk 2
      ⟨129, 130, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_28 :
    m7ba_08babbb_odBoxOk 2
      ⟨130, 131, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_29 :
    m7ba_08babbb_odBoxOk 2
      ⟨131, 132, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_30 :
    m7ba_08babbb_odBoxOk 2
      ⟨132, 133, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_31 :
    m7ba_08babbb_odBoxOk 2
      ⟨133, 134, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_32 :
    m7ba_08babbb_odBoxOk 2
      ⟨134, 135, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_33 :
    m7ba_08babbb_odBoxOk 2
      ⟨135, 136, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_34 :
    m7ba_08babbb_odBoxOk 2
      ⟨136, 137, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_35 :
    m7ba_08babbb_odBoxOk 2
      ⟨137, 138, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_36 :
    m7ba_08babbb_odBoxOk 2
      ⟨138, 139, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_37 :
    m7ba_08babbb_odBoxOk 2
      ⟨139, 140, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_38 :
    m7ba_08babbb_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_39 :
    m7ba_08babbb_odBoxOk 2
      ⟨141, 142, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_40 :
    m7ba_08babbb_odBoxOk 2
      ⟨142, 143, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_41 :
    m7ba_08babbb_odBoxOk 2
      ⟨143, 144, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_42 :
    m7ba_08babbb_odBoxOk 2
      ⟨144, 145, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_43 :
    m7ba_08babbb_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_44 :
    m7ba_08babbb_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_45 :
    m7ba_08babbb_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_46 :
    m7ba_08babbb_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_47 :
    m7ba_08babbb_odBoxOk 2
      ⟨149, 150, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_48 :
    m7ba_08babbb_odBoxOk 2
      ⟨150, 151, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_49 :
    m7ba_08babbb_odBoxOk 2
      ⟨151, 152, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_50 :
    m7ba_08babbb_odBoxOk 2
      ⟨152, 153, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_51 :
    m7ba_08babbb_odBoxOk 2
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_52 :
    m7ba_08babbb_odBoxOk 2
      ⟨154, 155, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_53 :
    m7ba_08babbb_odBoxOk 2
      ⟨155, 156, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_54 :
    m7ba_08babbb_odBoxOk 2
      ⟨78, 79, 16, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_55 :
    m7ba_08babbb_odBoxOk 2
      ⟨79, 80, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_56 :
    m7ba_08babbb_odBoxOk 2
      ⟨80, 81, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_57 :
    m7ba_08babbb_odBoxOk 2
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_58 :
    m7ba_08babbb_odBoxOk 2
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_59 :
    m7ba_08babbb_odBoxOk 2
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_60 :
    m7ba_08babbb_odBoxOk 2
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_61 :
    m7ba_08babbb_odBoxOk 2
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_62 :
    m7ba_08babbb_odBoxOk 2
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_63 :
    m7ba_08babbb_odBoxOk 2
      ⟨87, 88, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_64 :
    m7ba_08babbb_odBoxOk 2
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_65 :
    m7ba_08babbb_odBoxOk 2
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_66 :
    m7ba_08babbb_odBoxOk 2
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_67 :
    m7ba_08babbb_odBoxOk 2
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_68 :
    m7ba_08babbb_odBoxOk 2
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_69 :
    m7ba_08babbb_odBoxOk 2
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_70 :
    m7ba_08babbb_odBoxOk 2
      ⟨94, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_71 :
    m7ba_08babbb_odBoxOk 2
      ⟨95, 96, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_72 :
    m7ba_08babbb_odBoxOk 2
      ⟨96, 97, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_73 :
    m7ba_08babbb_odBoxOk 2
      ⟨97, 98, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_74 :
    m7ba_08babbb_odBoxOk 2
      ⟨98, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_75 :
    m7ba_08babbb_odBoxOk 2
      ⟨99, 100, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_76 :
    m7ba_08babbb_odBoxOk 2
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_77 :
    m7ba_08babbb_odBoxOk 2
      ⟨101, 102, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_78 :
    m7ba_08babbb_odBoxOk 2
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_79 :
    m7ba_08babbb_odBoxOk 2
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_80 :
    m7ba_08babbb_odBoxOk 2
      ⟨104, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_81 :
    m7ba_08babbb_odBoxOk 2
      ⟨105, 106, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_82 :
    m7ba_08babbb_odBoxOk 2
      ⟨106, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_83 :
    m7ba_08babbb_odBoxOk 2
      ⟨107, 108, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_84 :
    m7ba_08babbb_odBoxOk 2
      ⟨108, 109, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_85 :
    m7ba_08babbb_odBoxOk 2
      ⟨109, 110, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_86 :
    m7ba_08babbb_odBoxOk 2
      ⟨110, 111, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_87 :
    m7ba_08babbb_odBoxOk 2
      ⟨111, 112, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_88 :
    m7ba_08babbb_odBoxOk 2
      ⟨112, 113, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_89 :
    m7ba_08babbb_odBoxOk 2
      ⟨113, 114, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_90 :
    m7ba_08babbb_odBoxOk 2
      ⟨114, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_91 :
    m7ba_08babbb_odBoxOk 2
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_92 :
    m7ba_08babbb_odBoxOk 2
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_93 :
    m7ba_08babbb_odBoxOk 2
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_94 :
    m7ba_08babbb_odBoxOk 2
      ⟨59, 60, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_95 :
    m7ba_08babbb_odBoxOk 2
      ⟨60, 61, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_96 :
    m7ba_08babbb_odBoxOk 2
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_97 :
    m7ba_08babbb_odBoxOk 2
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_98 :
    m7ba_08babbb_odBoxOk 2
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_99 :
    m7ba_08babbb_odBoxOk 2
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_100 :
    m7ba_08babbb_odBoxOk 2
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_101 :
    m7ba_08babbb_odBoxOk 2
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_102 :
    m7ba_08babbb_odBoxOk 2
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_103 :
    m7ba_08babbb_odBoxOk 2
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_104 :
    m7ba_08babbb_odBoxOk 2
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_105 :
    m7ba_08babbb_odBoxOk 2
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_106 :
    m7ba_08babbb_odBoxOk 2
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_107 :
    m7ba_08babbb_odBoxOk 2
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_108 :
    m7ba_08babbb_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_109 :
    m7ba_08babbb_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_110 :
    m7ba_08babbb_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_111 :
    m7ba_08babbb_odBoxOk 2
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_112 :
    m7ba_08babbb_odBoxOk 2
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_113 :
    m7ba_08babbb_odBoxOk 2
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_114 :
    m7ba_08babbb_odBoxOk 2
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_115 :
    m7ba_08babbb_odBoxOk 2
      ⟨80, 81, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_116 :
    m7ba_08babbb_odBoxOk 2
      ⟨81, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_117 :
    m7ba_08babbb_odBoxOk 2
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_118 :
    m7ba_08babbb_odBoxOk 2
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_119 :
    m7ba_08babbb_odBoxOk 2
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_120 :
    m7ba_08babbb_odBoxOk 2
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_121 :
    m7ba_08babbb_odBoxOk 2
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_122 :
    m7ba_08babbb_odBoxOk 2
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_123 :
    m7ba_08babbb_odBoxOk 2
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_124 :
    m7ba_08babbb_odBoxOk 2
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_125 :
    m7ba_08babbb_odBoxOk 2
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_126 :
    m7ba_08babbb_odBoxOk 2
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_127 :
    m7ba_08babbb_odBoxOk 2
      ⟨103, 105, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_128 :
    m7ba_08babbb_odBoxOk 2
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_129 :
    m7ba_08babbb_odBoxOk 2
      ⟨107, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_130 :
    m7ba_08babbb_odBoxOk 2
      ⟨109, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_131 :
    m7ba_08babbb_odBoxOk 2
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_132 :
    m7ba_08babbb_odBoxOk 2
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_133 :
    m7ba_08babbb_odBoxOk 2
      ⟨119, 123, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_134 :
    m7ba_08babbb_odBoxOk 2
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_135 :
    m7ba_08babbb_odBoxOk 2
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_136 :
    m7ba_08babbb_odBoxOk 2
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_137 :
    m7ba_08babbb_odBoxOk 2
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_138 :
    m7ba_08babbb_odBoxOk 2
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_139 :
    m7ba_08babbb_odBoxOk 2
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_140 :
    m7ba_08babbb_odBoxOk 2
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_141 :
    m7ba_08babbb_odBoxOk 2
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_142 :
    m7ba_08babbb_odBoxOk 2
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_143 :
    m7ba_08babbb_odBoxOk 2
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_144 :
    m7ba_08babbb_odBoxOk 2
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_145 :
    m7ba_08babbb_odBoxOk 2
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_146 :
    m7ba_08babbb_odBoxOk 2
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_147 :
    m7ba_08babbb_odBoxOk 2
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_148 :
    m7ba_08babbb_odBoxOk 2
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_149 :
    m7ba_08babbb_odBoxOk 2
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_150 :
    m7ba_08babbb_odBoxOk 2
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_151 :
    m7ba_08babbb_odBoxOk 2
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_152 :
    m7ba_08babbb_odBoxOk 2
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_153 :
    m7ba_08babbb_odBoxOk 2
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_154 :
    m7ba_08babbb_odBoxOk 2
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_155 :
    m7ba_08babbb_odBoxOk 2
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_156 :
    m7ba_08babbb_odBoxOk 2
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_157 :
    m7ba_08babbb_odBoxOk 2
      ⟨267, 283, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_158 :
    m7ba_08babbb_odBoxOk 2
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_159 :
    m7ba_08babbb_odBoxOk 2
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_160 :
    m7ba_08babbb_odBoxOk 2
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_161 :
    m7ba_08babbb_odBoxOk 2
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_162 :
    m7ba_08babbb_odBoxOk 2
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_163 :
    m7ba_08babbb_odBoxOk 2
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      84 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      3 1 (m7ba_08babbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_59 <|
  hr
private theorem m7ba_08babbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      89 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      84 16 (m7ba_08babbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_119 <|
  hr
private theorem m7ba_08babbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      89 8 m7ba_08babbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babbb_od2_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08babbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babbb_pPos m7ba_08babbb_pNeg m7ba_08babbb_pPosCol m7ba_08babbb_pNegCol
      4099 4102 10675 10680 8000 2
      48 1
      3 1 m7ba_08babbb_od2_boxes = true :=
  m7ba_08babbb_od2_ok_s0 <|
  m7ba_08babbb_od2_ok_s1 <|
  m7ba_08babbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
