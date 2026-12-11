/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBA00Core

/-!
# Mixed Odd Chunk 0 for `[0.515,0.516]x[1.370937,1.371719]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m9sba_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sba_00_od0_0 :
    m9sba_00_odBoxOk 0
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_1 :
    m9sba_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_2 :
    m9sba_00_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_3 :
    m9sba_00_odBoxOk 0
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_4 :
    m9sba_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_5 :
    m9sba_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_6 :
    m9sba_00_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_7 :
    m9sba_00_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_8 :
    m9sba_00_odBoxOk 0
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_9 :
    m9sba_00_odBoxOk 0
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_10 :
    m9sba_00_odBoxOk 0
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_11 :
    m9sba_00_odBoxOk 0
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_12 :
    m9sba_00_odBoxOk 0
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_13 :
    m9sba_00_odBoxOk 0
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_14 :
    m9sba_00_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_15 :
    m9sba_00_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_16 :
    m9sba_00_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_17 :
    m9sba_00_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_18 :
    m9sba_00_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_19 :
    m9sba_00_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_20 :
    m9sba_00_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_21 :
    m9sba_00_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_22 :
    m9sba_00_odBoxOk 0
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_23 :
    m9sba_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_24 :
    m9sba_00_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_25 :
    m9sba_00_odBoxOk 0
      ⟨49, 50, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_26 :
    m9sba_00_odBoxOk 0
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_27 :
    m9sba_00_odBoxOk 0
      ⟨101, 102, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_28 :
    m9sba_00_odBoxOk 0
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_29 :
    m9sba_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_30 :
    m9sba_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_31 :
    m9sba_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_32 :
    m9sba_00_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_33 :
    m9sba_00_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_34 :
    m9sba_00_odBoxOk 0
      ⟨108, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_35 :
    m9sba_00_odBoxOk 0
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_36 :
    m9sba_00_odBoxOk 0
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_37 :
    m9sba_00_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_38 :
    m9sba_00_odBoxOk 0
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_39 :
    m9sba_00_odBoxOk 0
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_40 :
    m9sba_00_odBoxOk 0
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_41 :
    m9sba_00_odBoxOk 0
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_42 :
    m9sba_00_odBoxOk 0
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_43 :
    m9sba_00_odBoxOk 0
      ⟨452, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_44 :
    m9sba_00_odBoxOk 0
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_45 :
    m9sba_00_odBoxOk 0
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_46 :
    m9sba_00_odBoxOk 0
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_47 :
    m9sba_00_odBoxOk 0
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_48 :
    m9sba_00_odBoxOk 0
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_49 :
    m9sba_00_odBoxOk 0
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_50 :
    m9sba_00_odBoxOk 0
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_51 :
    m9sba_00_odBoxOk 0
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_52 :
    m9sba_00_odBoxOk 0
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_53 :
    m9sba_00_odBoxOk 0
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_54 :
    m9sba_00_odBoxOk 0
      ⟨463, 464, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_55 :
    m9sba_00_odBoxOk 0
      ⟨232, 233, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_56 :
    m9sba_00_odBoxOk 0
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_57 :
    m9sba_00_odBoxOk 0
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_58 :
    m9sba_00_odBoxOk 0
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_59 :
    m9sba_00_odBoxOk 0
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_60 :
    m9sba_00_odBoxOk 0
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_61 :
    m9sba_00_odBoxOk 0
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_62 :
    m9sba_00_odBoxOk 0
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_63 :
    m9sba_00_odBoxOk 0
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_64 :
    m9sba_00_odBoxOk 0
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_65 :
    m9sba_00_odBoxOk 0
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_66 :
    m9sba_00_odBoxOk 0
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_67 :
    m9sba_00_odBoxOk 0
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_68 :
    m9sba_00_odBoxOk 0
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_69 :
    m9sba_00_odBoxOk 0
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_70 :
    m9sba_00_odBoxOk 0
      ⟨127, 128, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_71 :
    m9sba_00_odBoxOk 0
      ⟨128, 129, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_72 :
    m9sba_00_odBoxOk 0
      ⟨129, 130, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_73 :
    m9sba_00_odBoxOk 0
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_74 :
    m9sba_00_odBoxOk 0
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_75 :
    m9sba_00_odBoxOk 0
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_76 :
    m9sba_00_odBoxOk 0
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_77 :
    m9sba_00_odBoxOk 0
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_78 :
    m9sba_00_odBoxOk 0
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_79 :
    m9sba_00_odBoxOk 0
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_80 :
    m9sba_00_odBoxOk 0
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_81 :
    m9sba_00_odBoxOk 0
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_82 :
    m9sba_00_odBoxOk 0
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_83 :
    m9sba_00_odBoxOk 0
      ⟨75, 76, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_84 :
    m9sba_00_odBoxOk 0
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_85 :
    m9sba_00_odBoxOk 0
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_86 :
    m9sba_00_odBoxOk 0
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_87 :
    m9sba_00_odBoxOk 0
      ⟨79, 81, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_88 :
    m9sba_00_odBoxOk 0
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_89 :
    m9sba_00_odBoxOk 0
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_90 :
    m9sba_00_odBoxOk 0
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_91 :
    m9sba_00_odBoxOk 0
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_92 :
    m9sba_00_odBoxOk 0
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_93 :
    m9sba_00_odBoxOk 0
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_94 :
    m9sba_00_odBoxOk 0
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_95 :
    m9sba_00_odBoxOk 0
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_96 :
    m9sba_00_odBoxOk 0
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_97 :
    m9sba_00_odBoxOk 0
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_98 :
    m9sba_00_odBoxOk 0
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_99 :
    m9sba_00_odBoxOk 0
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_100 :
    m9sba_00_odBoxOk 0
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_101 :
    m9sba_00_odBoxOk 0
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_102 :
    m9sba_00_odBoxOk 0
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_103 :
    m9sba_00_odBoxOk 0
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_104 :
    m9sba_00_odBoxOk 0
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_105 :
    m9sba_00_odBoxOk 0
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_106 :
    m9sba_00_odBoxOk 0
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_107 :
    m9sba_00_odBoxOk 0
      ⟨119, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_108 :
    m9sba_00_odBoxOk 0
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_109 :
    m9sba_00_odBoxOk 0
      ⟨127, 131, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_110 :
    m9sba_00_odBoxOk 0
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_111 :
    m9sba_00_odBoxOk 0
      ⟨135, 139, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_112 :
    m9sba_00_odBoxOk 0
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_113 :
    m9sba_00_odBoxOk 0
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_114 :
    m9sba_00_odBoxOk 0
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_115 :
    m9sba_00_odBoxOk 0
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_116 :
    m9sba_00_odBoxOk 0
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_117 :
    m9sba_00_odBoxOk 0
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_118 :
    m9sba_00_odBoxOk 0
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_119 :
    m9sba_00_odBoxOk 0
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_120 :
    m9sba_00_odBoxOk 0
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_121 :
    m9sba_00_odBoxOk 0
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_122 :
    m9sba_00_odBoxOk 0
      ⟨179, 183, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_123 :
    m9sba_00_odBoxOk 0
      ⟨183, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_124 :
    m9sba_00_odBoxOk 0
      ⟨187, 191, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_125 :
    m9sba_00_odBoxOk 0
      ⟨191, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_126 :
    m9sba_00_odBoxOk 0
      ⟨195, 199, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_127 :
    m9sba_00_odBoxOk 0
      ⟨199, 207, 8, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_128 :
    m9sba_00_odBoxOk 0
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_129 :
    m9sba_00_odBoxOk 0
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_130 :
    m9sba_00_odBoxOk 0
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_131 :
    m9sba_00_odBoxOk 0
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_132 :
    m9sba_00_odBoxOk 0
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_133 :
    m9sba_00_odBoxOk 0
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_134 :
    m9sba_00_odBoxOk 0
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_135 :
    m9sba_00_odBoxOk 0
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_136 :
    m9sba_00_odBoxOk 0
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_137 :
    m9sba_00_odBoxOk 0
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_138 :
    m9sba_00_odBoxOk 0
      ⟨287, 295, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_139 :
    m9sba_00_odBoxOk 0
      ⟨295, 303, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_140 :
    m9sba_00_odBoxOk 0
      ⟨303, 311, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_141 :
    m9sba_00_odBoxOk 0
      ⟨311, 319, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_142 :
    m9sba_00_odBoxOk 0
      ⟨319, 327, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_143 :
    m9sba_00_odBoxOk 0
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_144 :
    m9sba_00_odBoxOk 0
      ⟨335, 343, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_145 :
    m9sba_00_odBoxOk 0
      ⟨343, 359, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_146 :
    m9sba_00_odBoxOk 0
      ⟨718, 743, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_147 :
    m9sba_00_odBoxOk 0
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      237 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      3 1 (m9sba_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_59 <|
  hr
private theorem m9sba_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      171 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      237 32 (m9sba_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_119 <|
  hr
private theorem m9sba_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      171 8 m9sba_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od0_147 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sba_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 0
      48 1
      3 1 m9sba_00_od0_boxes = true :=
  m9sba_00_od0_ok_s0 <|
  m9sba_00_od0_ok_s1 <|
  m9sba_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
