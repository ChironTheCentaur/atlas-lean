/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A18abCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.517]x[1.21125,1.2125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8a_18ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_18ab_od1_0 :
    m8a_18ab_odBoxOk 1
      ⟨64, 65, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_1 :
    m8a_18ab_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_2 :
    m8a_18ab_odBoxOk 1
      ⟨66, 67, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_3 :
    m8a_18ab_odBoxOk 1
      ⟨67, 68, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_4 :
    m8a_18ab_odBoxOk 1
      ⟨34, 35, 16, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_5 :
    m8a_18ab_odBoxOk 1
      ⟨35, 36, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_6 :
    m8a_18ab_odBoxOk 1
      ⟨36, 37, 16, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_7 :
    m8a_18ab_odBoxOk 1
      ⟨37, 38, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_8 :
    m8a_18ab_odBoxOk 1
      ⟨38, 39, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_9 :
    m8a_18ab_odBoxOk 1
      ⟨39, 40, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_10 :
    m8a_18ab_odBoxOk 1
      ⟨80, 81, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_11 :
    m8a_18ab_odBoxOk 1
      ⟨81, 82, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_12 :
    m8a_18ab_odBoxOk 1
      ⟨41, 42, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_13 :
    m8a_18ab_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_14 :
    m8a_18ab_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_15 :
    m8a_18ab_odBoxOk 1
      ⟨44, 45, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_16 :
    m8a_18ab_odBoxOk 1
      ⟨45, 46, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_17 :
    m8a_18ab_odBoxOk 1
      ⟨46, 47, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_18 :
    m8a_18ab_odBoxOk 1
      ⟨47, 48, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_19 :
    m8a_18ab_odBoxOk 1
      ⟨48, 49, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_20 :
    m8a_18ab_odBoxOk 1
      ⟨49, 50, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_21 :
    m8a_18ab_odBoxOk 1
      ⟨50, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_22 :
    m8a_18ab_odBoxOk 1
      ⟨51, 52, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_23 :
    m8a_18ab_odBoxOk 1
      ⟨52, 53, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_24 :
    m8a_18ab_odBoxOk 1
      ⟨53, 55, 16, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_25 :
    m8a_18ab_odBoxOk 1
      ⟨55, 57, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_26 :
    m8a_18ab_odBoxOk 1
      ⟨57, 59, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_27 :
    m8a_18ab_odBoxOk 1
      ⟨59, 61, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_28 :
    m8a_18ab_odBoxOk 1
      ⟨61, 63, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_29 :
    m8a_18ab_odBoxOk 1
      ⟨63, 65, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_30 :
    m8a_18ab_odBoxOk 1
      ⟨65, 67, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_31 :
    m8a_18ab_odBoxOk 1
      ⟨67, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_32 :
    m8a_18ab_odBoxOk 1
      ⟨69, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_33 :
    m8a_18ab_odBoxOk 1
      ⟨71, 73, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_34 :
    m8a_18ab_odBoxOk 1
      ⟨73, 75, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_35 :
    m8a_18ab_odBoxOk 1
      ⟨75, 77, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_36 :
    m8a_18ab_odBoxOk 1
      ⟨77, 79, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_37 :
    m8a_18ab_odBoxOk 1
      ⟨79, 81, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_38 :
    m8a_18ab_odBoxOk 1
      ⟨81, 83, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_39 :
    m8a_18ab_odBoxOk 1
      ⟨83, 85, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_40 :
    m8a_18ab_odBoxOk 1
      ⟨85, 87, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_41 :
    m8a_18ab_odBoxOk 1
      ⟨87, 89, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_42 :
    m8a_18ab_odBoxOk 1
      ⟨89, 91, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_43 :
    m8a_18ab_odBoxOk 1
      ⟨91, 93, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_44 :
    m8a_18ab_odBoxOk 1
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_45 :
    m8a_18ab_odBoxOk 1
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_46 :
    m8a_18ab_odBoxOk 1
      ⟨97, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_47 :
    m8a_18ab_odBoxOk 1
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_48 :
    m8a_18ab_odBoxOk 1
      ⟨101, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_49 :
    m8a_18ab_odBoxOk 1
      ⟨103, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_50 :
    m8a_18ab_odBoxOk 1
      ⟨105, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_51 :
    m8a_18ab_odBoxOk 1
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_52 :
    m8a_18ab_odBoxOk 1
      ⟨109, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_53 :
    m8a_18ab_odBoxOk 1
      ⟨111, 113, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_54 :
    m8a_18ab_odBoxOk 1
      ⟨113, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_55 :
    m8a_18ab_odBoxOk 1
      ⟨115, 117, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_56 :
    m8a_18ab_odBoxOk 1
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_57 :
    m8a_18ab_odBoxOk 1
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_58 :
    m8a_18ab_odBoxOk 1
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_59 :
    m8a_18ab_odBoxOk 1
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_60 :
    m8a_18ab_odBoxOk 1
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_61 :
    m8a_18ab_odBoxOk 1
      ⟨122, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_62 :
    m8a_18ab_odBoxOk 1
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_63 :
    m8a_18ab_odBoxOk 1
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_64 :
    m8a_18ab_odBoxOk 1
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_65 :
    m8a_18ab_odBoxOk 1
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_66 :
    m8a_18ab_odBoxOk 1
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_67 :
    m8a_18ab_odBoxOk 1
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_68 :
    m8a_18ab_odBoxOk 1
      ⟨129, 130, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_69 :
    m8a_18ab_odBoxOk 1
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_70 :
    m8a_18ab_odBoxOk 1
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_71 :
    m8a_18ab_odBoxOk 1
      ⟨66, 67, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_72 :
    m8a_18ab_odBoxOk 1
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_73 :
    m8a_18ab_odBoxOk 1
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_74 :
    m8a_18ab_odBoxOk 1
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_75 :
    m8a_18ab_odBoxOk 1
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_76 :
    m8a_18ab_odBoxOk 1
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_77 :
    m8a_18ab_odBoxOk 1
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_78 :
    m8a_18ab_odBoxOk 1
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_79 :
    m8a_18ab_odBoxOk 1
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_80 :
    m8a_18ab_odBoxOk 1
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_81 :
    m8a_18ab_odBoxOk 1
      ⟨76, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_82 :
    m8a_18ab_odBoxOk 1
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_83 :
    m8a_18ab_odBoxOk 1
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_84 :
    m8a_18ab_odBoxOk 1
      ⟨79, 81, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_85 :
    m8a_18ab_odBoxOk 1
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_86 :
    m8a_18ab_odBoxOk 1
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_87 :
    m8a_18ab_odBoxOk 1
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_88 :
    m8a_18ab_odBoxOk 1
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_89 :
    m8a_18ab_odBoxOk 1
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_90 :
    m8a_18ab_odBoxOk 1
      ⟨91, 93, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_91 :
    m8a_18ab_odBoxOk 1
      ⟨93, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_92 :
    m8a_18ab_odBoxOk 1
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_93 :
    m8a_18ab_odBoxOk 1
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_94 :
    m8a_18ab_odBoxOk 1
      ⟨99, 101, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_95 :
    m8a_18ab_odBoxOk 1
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_96 :
    m8a_18ab_odBoxOk 1
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_97 :
    m8a_18ab_odBoxOk 1
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_98 :
    m8a_18ab_odBoxOk 1
      ⟨107, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_99 :
    m8a_18ab_odBoxOk 1
      ⟨111, 115, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_100 :
    m8a_18ab_odBoxOk 1
      ⟨115, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_101 :
    m8a_18ab_odBoxOk 1
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_102 :
    m8a_18ab_odBoxOk 1
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_103 :
    m8a_18ab_odBoxOk 1
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_104 :
    m8a_18ab_odBoxOk 1
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_105 :
    m8a_18ab_odBoxOk 1
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_106 :
    m8a_18ab_odBoxOk 1
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_107 :
    m8a_18ab_odBoxOk 1
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_108 :
    m8a_18ab_odBoxOk 1
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_109 :
    m8a_18ab_odBoxOk 1
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_110 :
    m8a_18ab_odBoxOk 1
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_111 :
    m8a_18ab_odBoxOk 1
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_112 :
    m8a_18ab_odBoxOk 1
      ⟨163, 171, 8, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_113 :
    m8a_18ab_odBoxOk 1
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_114 :
    m8a_18ab_odBoxOk 1
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_115 :
    m8a_18ab_odBoxOk 1
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_116 :
    m8a_18ab_odBoxOk 1
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_117 :
    m8a_18ab_odBoxOk 1
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_118 :
    m8a_18ab_odBoxOk 1
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_119 :
    m8a_18ab_odBoxOk 1
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_120 :
    m8a_18ab_odBoxOk 1
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_121 :
    m8a_18ab_odBoxOk 1
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_122 :
    m8a_18ab_odBoxOk 1
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_123 :
    m8a_18ab_odBoxOk 1
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_124 :
    m8a_18ab_odBoxOk 1
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_125 :
    m8a_18ab_odBoxOk 1
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_126 :
    m8a_18ab_odBoxOk 1
      ⟨275, 291, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_127 :
    m8a_18ab_odBoxOk 1
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_128 :
    m8a_18ab_odBoxOk 1
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_129 :
    m8a_18ab_odBoxOk 1
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_130 :
    m8a_18ab_odBoxOk 1
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_131 :
    m8a_18ab_odBoxOk 1
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_132 :
    m8a_18ab_odBoxOk 1
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      121 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      2 1 (m8a_18ab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_59 <|
  hr
private theorem m8a_18ab_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      227 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      121 16 (m8a_18ab_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_119 <|
  hr
private theorem m8a_18ab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      227 8 m8a_18ab_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od1_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_18ab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 1
      48 1
      2 1 m8a_18ab_od1_boxes = true :=
  m8a_18ab_od1_ok_s0 <|
  m8a_18ab_od1_ok_s1 <|
  m8a_18ab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
