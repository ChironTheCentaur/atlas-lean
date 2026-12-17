/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B30baCore

/-!
# Mixed Odd Chunk 5 for `[0.516,0.517]x[1.3525,1.35375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8b_30ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_30ba_od5_0 :
    m8b_30ba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_1 :
    m8b_30ba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_2 :
    m8b_30ba_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_3 :
    m8b_30ba_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_4 :
    m8b_30ba_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_5 :
    m8b_30ba_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_6 :
    m8b_30ba_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_7 :
    m8b_30ba_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_8 :
    m8b_30ba_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_9 :
    m8b_30ba_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_10 :
    m8b_30ba_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_11 :
    m8b_30ba_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_12 :
    m8b_30ba_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_13 :
    m8b_30ba_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_14 :
    m8b_30ba_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_15 :
    m8b_30ba_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_16 :
    m8b_30ba_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_17 :
    m8b_30ba_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_18 :
    m8b_30ba_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_19 :
    m8b_30ba_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_20 :
    m8b_30ba_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_21 :
    m8b_30ba_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_22 :
    m8b_30ba_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_23 :
    m8b_30ba_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_24 :
    m8b_30ba_odBoxOk 5
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_25 :
    m8b_30ba_odBoxOk 5
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_26 :
    m8b_30ba_odBoxOk 5
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_27 :
    m8b_30ba_odBoxOk 5
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_28 :
    m8b_30ba_odBoxOk 5
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_29 :
    m8b_30ba_odBoxOk 5
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_30 :
    m8b_30ba_odBoxOk 5
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_31 :
    m8b_30ba_odBoxOk 5
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_32 :
    m8b_30ba_odBoxOk 5
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_33 :
    m8b_30ba_odBoxOk 5
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_34 :
    m8b_30ba_odBoxOk 5
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_35 :
    m8b_30ba_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_36 :
    m8b_30ba_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_37 :
    m8b_30ba_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_38 :
    m8b_30ba_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_39 :
    m8b_30ba_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_40 :
    m8b_30ba_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_41 :
    m8b_30ba_odBoxOk 5
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_42 :
    m8b_30ba_odBoxOk 5
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_43 :
    m8b_30ba_odBoxOk 5
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_44 :
    m8b_30ba_odBoxOk 5
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_45 :
    m8b_30ba_odBoxOk 5
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_46 :
    m8b_30ba_odBoxOk 5
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_47 :
    m8b_30ba_odBoxOk 5
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_48 :
    m8b_30ba_odBoxOk 5
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_49 :
    m8b_30ba_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_50 :
    m8b_30ba_odBoxOk 5
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_51 :
    m8b_30ba_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_52 :
    m8b_30ba_odBoxOk 5
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_53 :
    m8b_30ba_odBoxOk 5
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_54 :
    m8b_30ba_odBoxOk 5
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_55 :
    m8b_30ba_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_56 :
    m8b_30ba_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_57 :
    m8b_30ba_odBoxOk 5
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_58 :
    m8b_30ba_odBoxOk 5
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_59 :
    m8b_30ba_odBoxOk 5
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_60 :
    m8b_30ba_odBoxOk 5
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_61 :
    m8b_30ba_odBoxOk 5
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_62 :
    m8b_30ba_odBoxOk 5
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_63 :
    m8b_30ba_odBoxOk 5
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_64 :
    m8b_30ba_odBoxOk 5
      ⟨139, 140, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_65 :
    m8b_30ba_odBoxOk 5
      ⟨70, 71, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_66 :
    m8b_30ba_odBoxOk 5
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_67 :
    m8b_30ba_odBoxOk 5
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_68 :
    m8b_30ba_odBoxOk 5
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_69 :
    m8b_30ba_odBoxOk 5
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_70 :
    m8b_30ba_odBoxOk 5
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_71 :
    m8b_30ba_odBoxOk 5
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_72 :
    m8b_30ba_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_73 :
    m8b_30ba_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_74 :
    m8b_30ba_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_75 :
    m8b_30ba_odBoxOk 5
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_76 :
    m8b_30ba_odBoxOk 5
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_77 :
    m8b_30ba_odBoxOk 5
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_78 :
    m8b_30ba_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_79 :
    m8b_30ba_odBoxOk 5
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_80 :
    m8b_30ba_odBoxOk 5
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_81 :
    m8b_30ba_odBoxOk 5
      ⟨43, 44, 4, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_82 :
    m8b_30ba_odBoxOk 5
      ⟨44, 45, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_83 :
    m8b_30ba_odBoxOk 5
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_84 :
    m8b_30ba_odBoxOk 5
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_85 :
    m8b_30ba_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_86 :
    m8b_30ba_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_87 :
    m8b_30ba_odBoxOk 5
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_88 :
    m8b_30ba_odBoxOk 5
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_89 :
    m8b_30ba_odBoxOk 5
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_90 :
    m8b_30ba_odBoxOk 5
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_91 :
    m8b_30ba_odBoxOk 5
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_92 :
    m8b_30ba_odBoxOk 5
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_93 :
    m8b_30ba_odBoxOk 5
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_94 :
    m8b_30ba_odBoxOk 5
      ⟨28, 29, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_95 :
    m8b_30ba_odBoxOk 5
      ⟨29, 30, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_96 :
    m8b_30ba_odBoxOk 5
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_97 :
    m8b_30ba_odBoxOk 5
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_98 :
    m8b_30ba_odBoxOk 5
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_99 :
    m8b_30ba_odBoxOk 5
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_100 :
    m8b_30ba_odBoxOk 5
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_101 :
    m8b_30ba_odBoxOk 5
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_102 :
    m8b_30ba_odBoxOk 5
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_103 :
    m8b_30ba_odBoxOk 5
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_104 :
    m8b_30ba_odBoxOk 5
      ⟨19, 20, 1, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_105 :
    m8b_30ba_odBoxOk 5
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_106 :
    m8b_30ba_odBoxOk 5
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_107 :
    m8b_30ba_odBoxOk 5
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_108 :
    m8b_30ba_odBoxOk 5
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_109 :
    m8b_30ba_odBoxOk 5
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_110 :
    m8b_30ba_odBoxOk 5
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_111 :
    m8b_30ba_odBoxOk 5
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_112 :
    m8b_30ba_odBoxOk 5
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_113 :
    m8b_30ba_odBoxOk 5
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_114 :
    m8b_30ba_odBoxOk 5
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_115 :
    m8b_30ba_odBoxOk 5
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_116 :
    m8b_30ba_odBoxOk 5
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_117 :
    m8b_30ba_odBoxOk 5
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_118 :
    m8b_30ba_odBoxOk 5
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_119 :
    m8b_30ba_odBoxOk 5
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_120 :
    m8b_30ba_odBoxOk 5
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_121 :
    m8b_30ba_odBoxOk 5
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_122 :
    m8b_30ba_odBoxOk 5
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_30ba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      135 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      6 1 (m8b_30ba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_59 <|
  hr
private theorem m8b_30ba_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      41 1 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      135 16 (m8b_30ba_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_119 <|
  hr
private theorem m8b_30ba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      41 1 m8b_30ba_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_30ba_od5_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_30ba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_30ba_pPos m8b_30ba_pNeg m8b_30ba_pPosCol m8b_30ba_pNegCol
      2064 2068 5410 5415 4000 5
      48 1
      6 1 m8b_30ba_od5_boxes = true :=
  m8b_30ba_od5_ok_s0 <|
  m8b_30ba_od5_ok_s1 <|
  m8b_30ba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
