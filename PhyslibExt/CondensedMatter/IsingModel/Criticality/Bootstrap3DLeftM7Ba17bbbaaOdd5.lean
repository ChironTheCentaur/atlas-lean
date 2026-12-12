/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbaaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.514625]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_17bbbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbaa_od5_0 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨96, 97, 16, 42, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_1 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_2 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_3 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_4 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_5 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨101, 102, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_6 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨102, 103, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_7 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_8 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_9 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_10 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_11 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_12 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_13 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_14 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_15 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_16 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_17 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_18 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_19 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_20 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_21 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_22 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_23 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_24 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_25 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_26 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨225, 226, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_27 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨452, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_28 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_29 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_30 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_31 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_32 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_33 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_34 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_35 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_36 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_37 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_38 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_39 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨464, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_40 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨465, 466, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_41 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨466, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_42 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨467, 468, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_43 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨234, 235, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_44 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_45 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_46 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_47 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_48 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_49 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_50 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_51 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_52 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_53 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_54 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_55 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_56 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_57 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_58 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_59 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨129, 130, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_60 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_61 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_62 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_63 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_64 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_65 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_66 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_67 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_68 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_69 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨74, 75, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_70 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨75, 76, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_71 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨38, 39, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_72 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_73 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_74 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_75 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨42, 43, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_76 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨43, 44, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_77 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨44, 45, 4, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_78 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨45, 46, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_79 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨46, 47, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_80 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_81 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_82 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨49, 50, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_83 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨50, 51, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_84 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨51, 52, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_85 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨26, 27, 2, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_86 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨27, 28, 2, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_87 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨28, 29, 2, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_88 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨29, 30, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_89 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_90 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_91 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_92 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_93 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_94 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_95 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_96 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨37, 38, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_97 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨38, 39, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_98 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨39, 41, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_99 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_100 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_101 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_102 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_103 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_104 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_105 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_106 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_107 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_108 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_109 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_110 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨63, 67, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_111 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_112 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_113 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_114 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_115 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_116 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_117 :
    m7ba_17bbbaa_odBoxOk 5
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbaa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 5
      48 1
      130 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 5
      48 1
      6 1 (m7ba_17bbbaa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_59 <|
  hr
private theorem m7ba_17bbbaa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 5
      48 1
      130 16 m7ba_17bbbaa_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbaa_od5_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbaa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbaa_pPos m7ba_17bbbaa_pNeg m7ba_17bbbaa_pPosCol m7ba_17bbbaa_pNegCol
      4114 4117 10670 10675 8000 5
      48 1
      6 1 m7ba_17bbbaa_od5_boxes = true :=
  m7ba_17bbbaa_od5_ok_s0 <|
  m7ba_17bbbaa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
