/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aaabCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.5165]x[1.280625,1.28125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8b_16aaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aaab_od5_0 :
    m8b_16aaab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_1 :
    m8b_16aaab_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_2 :
    m8b_16aaab_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_3 :
    m8b_16aaab_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_4 :
    m8b_16aaab_odBoxOk 5
      ⟨199, 200, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_5 :
    m8b_16aaab_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_6 :
    m8b_16aaab_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_7 :
    m8b_16aaab_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_8 :
    m8b_16aaab_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_9 :
    m8b_16aaab_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_10 :
    m8b_16aaab_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_11 :
    m8b_16aaab_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_12 :
    m8b_16aaab_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_13 :
    m8b_16aaab_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_14 :
    m8b_16aaab_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_15 :
    m8b_16aaab_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_16 :
    m8b_16aaab_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_17 :
    m8b_16aaab_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_18 :
    m8b_16aaab_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_19 :
    m8b_16aaab_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_20 :
    m8b_16aaab_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_21 :
    m8b_16aaab_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_22 :
    m8b_16aaab_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_23 :
    m8b_16aaab_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_24 :
    m8b_16aaab_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_25 :
    m8b_16aaab_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_26 :
    m8b_16aaab_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_27 :
    m8b_16aaab_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_28 :
    m8b_16aaab_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_29 :
    m8b_16aaab_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_30 :
    m8b_16aaab_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_31 :
    m8b_16aaab_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_32 :
    m8b_16aaab_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_33 :
    m8b_16aaab_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_34 :
    m8b_16aaab_odBoxOk 5
      ⟨436, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_35 :
    m8b_16aaab_odBoxOk 5
      ⟨437, 438, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_36 :
    m8b_16aaab_odBoxOk 5
      ⟨219, 220, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_37 :
    m8b_16aaab_odBoxOk 5
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_38 :
    m8b_16aaab_odBoxOk 5
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_39 :
    m8b_16aaab_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_40 :
    m8b_16aaab_odBoxOk 5
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_41 :
    m8b_16aaab_odBoxOk 5
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_42 :
    m8b_16aaab_odBoxOk 5
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_43 :
    m8b_16aaab_odBoxOk 5
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_44 :
    m8b_16aaab_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_45 :
    m8b_16aaab_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_46 :
    m8b_16aaab_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_47 :
    m8b_16aaab_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_48 :
    m8b_16aaab_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_49 :
    m8b_16aaab_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_50 :
    m8b_16aaab_odBoxOk 5
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_51 :
    m8b_16aaab_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_52 :
    m8b_16aaab_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_53 :
    m8b_16aaab_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_54 :
    m8b_16aaab_odBoxOk 5
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_55 :
    m8b_16aaab_odBoxOk 5
      ⟨119, 120, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_56 :
    m8b_16aaab_odBoxOk 5
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_57 :
    m8b_16aaab_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_58 :
    m8b_16aaab_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_59 :
    m8b_16aaab_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_60 :
    m8b_16aaab_odBoxOk 5
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_61 :
    m8b_16aaab_odBoxOk 5
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_62 :
    m8b_16aaab_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_63 :
    m8b_16aaab_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_64 :
    m8b_16aaab_odBoxOk 5
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_65 :
    m8b_16aaab_odBoxOk 5
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_66 :
    m8b_16aaab_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_67 :
    m8b_16aaab_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_68 :
    m8b_16aaab_odBoxOk 5
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_69 :
    m8b_16aaab_odBoxOk 5
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_70 :
    m8b_16aaab_odBoxOk 5
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_71 :
    m8b_16aaab_odBoxOk 5
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_72 :
    m8b_16aaab_odBoxOk 5
      ⟨68, 69, 8, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_73 :
    m8b_16aaab_odBoxOk 5
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_74 :
    m8b_16aaab_odBoxOk 5
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_75 :
    m8b_16aaab_odBoxOk 5
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_76 :
    m8b_16aaab_odBoxOk 5
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_77 :
    m8b_16aaab_odBoxOk 5
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_78 :
    m8b_16aaab_odBoxOk 5
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_79 :
    m8b_16aaab_odBoxOk 5
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_80 :
    m8b_16aaab_odBoxOk 5
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_81 :
    m8b_16aaab_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_82 :
    m8b_16aaab_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_83 :
    m8b_16aaab_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_84 :
    m8b_16aaab_odBoxOk 5
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_85 :
    m8b_16aaab_odBoxOk 5
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_86 :
    m8b_16aaab_odBoxOk 5
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_87 :
    m8b_16aaab_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_88 :
    m8b_16aaab_odBoxOk 5
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_89 :
    m8b_16aaab_odBoxOk 5
      ⟨85, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_90 :
    m8b_16aaab_odBoxOk 5
      ⟨87, 89, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_91 :
    m8b_16aaab_odBoxOk 5
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_92 :
    m8b_16aaab_odBoxOk 5
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_93 :
    m8b_16aaab_odBoxOk 5
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_94 :
    m8b_16aaab_odBoxOk 5
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_95 :
    m8b_16aaab_odBoxOk 5
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_96 :
    m8b_16aaab_odBoxOk 5
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_97 :
    m8b_16aaab_odBoxOk 5
      ⟨101, 103, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_98 :
    m8b_16aaab_odBoxOk 5
      ⟨103, 105, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_99 :
    m8b_16aaab_odBoxOk 5
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_100 :
    m8b_16aaab_odBoxOk 5
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_101 :
    m8b_16aaab_odBoxOk 5
      ⟨109, 113, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_102 :
    m8b_16aaab_odBoxOk 5
      ⟨113, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_103 :
    m8b_16aaab_odBoxOk 5
      ⟨117, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_104 :
    m8b_16aaab_odBoxOk 5
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_105 :
    m8b_16aaab_odBoxOk 5
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_106 :
    m8b_16aaab_odBoxOk 5
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_107 :
    m8b_16aaab_odBoxOk 5
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_108 :
    m8b_16aaab_odBoxOk 5
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_109 :
    m8b_16aaab_odBoxOk 5
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_110 :
    m8b_16aaab_odBoxOk 5
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_111 :
    m8b_16aaab_odBoxOk 5
      ⟨149, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_112 :
    m8b_16aaab_odBoxOk 5
      ⟨153, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_113 :
    m8b_16aaab_odBoxOk 5
      ⟨161, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_114 :
    m8b_16aaab_odBoxOk 5
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_115 :
    m8b_16aaab_odBoxOk 5
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_116 :
    m8b_16aaab_odBoxOk 5
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_117 :
    m8b_16aaab_odBoxOk 5
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_118 :
    m8b_16aaab_odBoxOk 5
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_119 :
    m8b_16aaab_odBoxOk 5
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_120 :
    m8b_16aaab_odBoxOk 5
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_121 :
    m8b_16aaab_odBoxOk 5
      ⟨225, 233, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_122 :
    m8b_16aaab_odBoxOk 5
      ⟨233, 249, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_123 :
    m8b_16aaab_odBoxOk 5
      ⟨249, 265, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_124 :
    m8b_16aaab_odBoxOk 5
      ⟨265, 281, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_125 :
    m8b_16aaab_odBoxOk 5
      ⟨281, 297, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_126 :
    m8b_16aaab_odBoxOk 5
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_127 :
    m8b_16aaab_odBoxOk 5
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_128 :
    m8b_16aaab_odBoxOk 5
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_129 :
    m8b_16aaab_odBoxOk 5
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_130 :
    m8b_16aaab_odBoxOk 5
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aaab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      124 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      6 1 (m8b_16aaab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_59 <|
  hr
private theorem m8b_16aaab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      217 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      124 16 (m8b_16aaab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_119 <|
  hr
private theorem m8b_16aaab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      217 8 m8b_16aaab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aaab_od5_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aaab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aaab_pPos m8b_16aaab_pNeg m8b_16aaab_pPosCol m8b_16aaab_pNegCol
      4128 4132 10245 10250 8000 5
      48 1
      6 1 m8b_16aaab_od5_boxes = true :=
  m8b_16aaab_od5_ok_s0 <|
  m8b_16aaab_od5_ok_s1 <|
  m8b_16aaab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
