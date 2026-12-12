/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00abCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.2615,1.263]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3b_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00ab_od5_0 :
    b3b_00ab_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_1 :
    b3b_00ab_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_2 :
    b3b_00ab_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_3 :
    b3b_00ab_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_4 :
    b3b_00ab_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_5 :
    b3b_00ab_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_6 :
    b3b_00ab_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_7 :
    b3b_00ab_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_8 :
    b3b_00ab_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_9 :
    b3b_00ab_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_10 :
    b3b_00ab_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_11 :
    b3b_00ab_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_12 :
    b3b_00ab_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_13 :
    b3b_00ab_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_14 :
    b3b_00ab_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_15 :
    b3b_00ab_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_16 :
    b3b_00ab_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_17 :
    b3b_00ab_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_18 :
    b3b_00ab_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_19 :
    b3b_00ab_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_20 :
    b3b_00ab_odBoxOk 5
      ⟨211, 212, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_21 :
    b3b_00ab_odBoxOk 5
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_22 :
    b3b_00ab_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_23 :
    b3b_00ab_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_24 :
    b3b_00ab_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_25 :
    b3b_00ab_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_26 :
    b3b_00ab_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_27 :
    b3b_00ab_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_28 :
    b3b_00ab_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_29 :
    b3b_00ab_odBoxOk 5
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_30 :
    b3b_00ab_odBoxOk 5
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_31 :
    b3b_00ab_odBoxOk 5
      ⟨222, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_32 :
    b3b_00ab_odBoxOk 5
      ⟨223, 225, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_33 :
    b3b_00ab_odBoxOk 5
      ⟨225, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_34 :
    b3b_00ab_odBoxOk 5
      ⟨227, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_35 :
    b3b_00ab_odBoxOk 5
      ⟨229, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_36 :
    b3b_00ab_odBoxOk 5
      ⟨231, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_37 :
    b3b_00ab_odBoxOk 5
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_38 :
    b3b_00ab_odBoxOk 5
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_39 :
    b3b_00ab_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_40 :
    b3b_00ab_odBoxOk 5
      ⟨239, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_41 :
    b3b_00ab_odBoxOk 5
      ⟨241, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_42 :
    b3b_00ab_odBoxOk 5
      ⟨243, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_43 :
    b3b_00ab_odBoxOk 5
      ⟨245, 247, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_44 :
    b3b_00ab_odBoxOk 5
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_45 :
    b3b_00ab_odBoxOk 5
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_46 :
    b3b_00ab_odBoxOk 5
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_47 :
    b3b_00ab_odBoxOk 5
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_48 :
    b3b_00ab_odBoxOk 5
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_49 :
    b3b_00ab_odBoxOk 5
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_50 :
    b3b_00ab_odBoxOk 5
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_51 :
    b3b_00ab_odBoxOk 5
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_52 :
    b3b_00ab_odBoxOk 5
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_53 :
    b3b_00ab_odBoxOk 5
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_54 :
    b3b_00ab_odBoxOk 5
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_55 :
    b3b_00ab_odBoxOk 5
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_56 :
    b3b_00ab_odBoxOk 5
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_57 :
    b3b_00ab_odBoxOk 5
      ⟨260, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_58 :
    b3b_00ab_odBoxOk 5
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_59 :
    b3b_00ab_odBoxOk 5
      ⟨262, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_60 :
    b3b_00ab_odBoxOk 5
      ⟨263, 264, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_61 :
    b3b_00ab_odBoxOk 5
      ⟨264, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_62 :
    b3b_00ab_odBoxOk 5
      ⟨265, 266, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_63 :
    b3b_00ab_odBoxOk 5
      ⟨133, 134, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_64 :
    b3b_00ab_odBoxOk 5
      ⟨134, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_65 :
    b3b_00ab_odBoxOk 5
      ⟨135, 136, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_66 :
    b3b_00ab_odBoxOk 5
      ⟨136, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_67 :
    b3b_00ab_odBoxOk 5
      ⟨137, 138, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_68 :
    b3b_00ab_odBoxOk 5
      ⟨138, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_69 :
    b3b_00ab_odBoxOk 5
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_70 :
    b3b_00ab_odBoxOk 5
      ⟨140, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_71 :
    b3b_00ab_odBoxOk 5
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_72 :
    b3b_00ab_odBoxOk 5
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_73 :
    b3b_00ab_odBoxOk 5
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_74 :
    b3b_00ab_odBoxOk 5
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_75 :
    b3b_00ab_odBoxOk 5
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_76 :
    b3b_00ab_odBoxOk 5
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_77 :
    b3b_00ab_odBoxOk 5
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_78 :
    b3b_00ab_odBoxOk 5
      ⟨74, 75, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_79 :
    b3b_00ab_odBoxOk 5
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_80 :
    b3b_00ab_odBoxOk 5
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_81 :
    b3b_00ab_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_82 :
    b3b_00ab_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_83 :
    b3b_00ab_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_84 :
    b3b_00ab_odBoxOk 5
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_85 :
    b3b_00ab_odBoxOk 5
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_86 :
    b3b_00ab_odBoxOk 5
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_87 :
    b3b_00ab_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_88 :
    b3b_00ab_odBoxOk 5
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_89 :
    b3b_00ab_odBoxOk 5
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_90 :
    b3b_00ab_odBoxOk 5
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_91 :
    b3b_00ab_odBoxOk 5
      ⟨87, 89, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_92 :
    b3b_00ab_odBoxOk 5
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_93 :
    b3b_00ab_odBoxOk 5
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_94 :
    b3b_00ab_odBoxOk 5
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_95 :
    b3b_00ab_odBoxOk 5
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_96 :
    b3b_00ab_odBoxOk 5
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_97 :
    b3b_00ab_odBoxOk 5
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_98 :
    b3b_00ab_odBoxOk 5
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_99 :
    b3b_00ab_odBoxOk 5
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_100 :
    b3b_00ab_odBoxOk 5
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_101 :
    b3b_00ab_odBoxOk 5
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_102 :
    b3b_00ab_odBoxOk 5
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_103 :
    b3b_00ab_odBoxOk 5
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_104 :
    b3b_00ab_odBoxOk 5
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_105 :
    b3b_00ab_odBoxOk 5
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_106 :
    b3b_00ab_odBoxOk 5
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_107 :
    b3b_00ab_odBoxOk 5
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_108 :
    b3b_00ab_odBoxOk 5
      ⟨127, 131, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_109 :
    b3b_00ab_odBoxOk 5
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_110 :
    b3b_00ab_odBoxOk 5
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_111 :
    b3b_00ab_odBoxOk 5
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_112 :
    b3b_00ab_odBoxOk 5
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_113 :
    b3b_00ab_odBoxOk 5
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_114 :
    b3b_00ab_odBoxOk 5
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_115 :
    b3b_00ab_odBoxOk 5
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_116 :
    b3b_00ab_odBoxOk 5
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_117 :
    b3b_00ab_odBoxOk 5
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_118 :
    b3b_00ab_odBoxOk 5
      ⟨167, 175, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_119 :
    b3b_00ab_odBoxOk 5
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_120 :
    b3b_00ab_odBoxOk 5
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_121 :
    b3b_00ab_odBoxOk 5
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_122 :
    b3b_00ab_odBoxOk 5
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_123 :
    b3b_00ab_odBoxOk 5
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_124 :
    b3b_00ab_odBoxOk 5
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_125 :
    b3b_00ab_odBoxOk 5
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_126 :
    b3b_00ab_odBoxOk 5
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_127 :
    b3b_00ab_odBoxOk 5
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_128 :
    b3b_00ab_odBoxOk 5
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_129 :
    b3b_00ab_odBoxOk 5
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_130 :
    b3b_00ab_odBoxOk 5
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_131 :
    b3b_00ab_odBoxOk 5
      ⟨271, 287, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_132 :
    b3b_00ab_odBoxOk 5
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_133 :
    b3b_00ab_odBoxOk 5
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_134 :
    b3b_00ab_odBoxOk 5
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_135 :
    b3b_00ab_odBoxOk 5
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_136 :
    b3b_00ab_odBoxOk 5
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_137 :
    b3b_00ab_odBoxOk 5
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_00ab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      263 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      6 1 (b3b_00ab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_59 <|
  hr
private theorem b3b_00ab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      183 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      263 32 (b3b_00ab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_119 <|
  hr
private theorem b3b_00ab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      183 8 b3b_00ab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_00ab_od5_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_00ab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00ab_pPos b3b_00ab_pNeg b3b_00ab_pPosCol b3b_00ab_pNegCol
      5170 5184 12615 12630 10000 5
      48 1
      6 1 b3b_00ab_od5_boxes = true :=
  b3b_00ab_od5_ok_s0 <|
  b3b_00ab_od5_ok_s1 <|
  b3b_00ab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
