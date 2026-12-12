/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A09aCore

/-!
# Mixed Odd Chunk 1 for `[0.515,0.516]x[1.245,1.2475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8a_09a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_09a_od1_0 :
    m8a_09a_odBoxOk 1
      ⟨64, 65, 32, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_1 :
    m8a_09a_odBoxOk 1
      ⟨65, 66, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_2 :
    m8a_09a_odBoxOk 1
      ⟨66, 67, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_3 :
    m8a_09a_odBoxOk 1
      ⟨67, 68, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_4 :
    m8a_09a_odBoxOk 1
      ⟨68, 69, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_5 :
    m8a_09a_odBoxOk 1
      ⟨69, 70, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_6 :
    m8a_09a_odBoxOk 1
      ⟨35, 36, 16, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_7 :
    m8a_09a_odBoxOk 1
      ⟨36, 37, 16, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_8 :
    m8a_09a_odBoxOk 1
      ⟨37, 38, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_9 :
    m8a_09a_odBoxOk 1
      ⟨38, 39, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_10 :
    m8a_09a_odBoxOk 1
      ⟨39, 40, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_11 :
    m8a_09a_odBoxOk 1
      ⟨80, 81, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_12 :
    m8a_09a_odBoxOk 1
      ⟨81, 82, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_13 :
    m8a_09a_odBoxOk 1
      ⟨82, 83, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_14 :
    m8a_09a_odBoxOk 1
      ⟨83, 85, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_15 :
    m8a_09a_odBoxOk 1
      ⟨85, 87, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_16 :
    m8a_09a_odBoxOk 1
      ⟨87, 89, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_17 :
    m8a_09a_odBoxOk 1
      ⟨89, 91, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_18 :
    m8a_09a_odBoxOk 1
      ⟨91, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_19 :
    m8a_09a_odBoxOk 1
      ⟨93, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_20 :
    m8a_09a_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_21 :
    m8a_09a_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_22 :
    m8a_09a_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_23 :
    m8a_09a_odBoxOk 1
      ⟨101, 103, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_24 :
    m8a_09a_odBoxOk 1
      ⟨103, 105, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_25 :
    m8a_09a_odBoxOk 1
      ⟨105, 107, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_26 :
    m8a_09a_odBoxOk 1
      ⟨107, 111, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_27 :
    m8a_09a_odBoxOk 1
      ⟨111, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_28 :
    m8a_09a_odBoxOk 1
      ⟨115, 119, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_29 :
    m8a_09a_odBoxOk 1
      ⟨119, 123, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_30 :
    m8a_09a_odBoxOk 1
      ⟨123, 127, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_31 :
    m8a_09a_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_32 :
    m8a_09a_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_33 :
    m8a_09a_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_34 :
    m8a_09a_odBoxOk 1
      ⟨139, 143, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_35 :
    m8a_09a_odBoxOk 1
      ⟨143, 147, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_36 :
    m8a_09a_odBoxOk 1
      ⟨147, 151, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_37 :
    m8a_09a_odBoxOk 1
      ⟨151, 155, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_38 :
    m8a_09a_odBoxOk 1
      ⟨155, 159, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_39 :
    m8a_09a_odBoxOk 1
      ⟨159, 163, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_40 :
    m8a_09a_odBoxOk 1
      ⟨163, 167, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_41 :
    m8a_09a_odBoxOk 1
      ⟨167, 171, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_42 :
    m8a_09a_odBoxOk 1
      ⟨171, 175, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_43 :
    m8a_09a_odBoxOk 1
      ⟨175, 179, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_44 :
    m8a_09a_odBoxOk 1
      ⟨179, 183, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_45 :
    m8a_09a_odBoxOk 1
      ⟨183, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_46 :
    m8a_09a_odBoxOk 1
      ⟨187, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_47 :
    m8a_09a_odBoxOk 1
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_48 :
    m8a_09a_odBoxOk 1
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_49 :
    m8a_09a_odBoxOk 1
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_50 :
    m8a_09a_odBoxOk 1
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_51 :
    m8a_09a_odBoxOk 1
      ⟨207, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_52 :
    m8a_09a_odBoxOk 1
      ⟨211, 215, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_53 :
    m8a_09a_odBoxOk 1
      ⟨215, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_54 :
    m8a_09a_odBoxOk 1
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_55 :
    m8a_09a_odBoxOk 1
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_56 :
    m8a_09a_odBoxOk 1
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_57 :
    m8a_09a_odBoxOk 1
      ⟨231, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_58 :
    m8a_09a_odBoxOk 1
      ⟨235, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_59 :
    m8a_09a_odBoxOk 1
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_60 :
    m8a_09a_odBoxOk 1
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_61 :
    m8a_09a_odBoxOk 1
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_62 :
    m8a_09a_odBoxOk 1
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_63 :
    m8a_09a_odBoxOk 1
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_64 :
    m8a_09a_odBoxOk 1
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_65 :
    m8a_09a_odBoxOk 1
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_66 :
    m8a_09a_odBoxOk 1
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_67 :
    m8a_09a_odBoxOk 1
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_68 :
    m8a_09a_odBoxOk 1
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_69 :
    m8a_09a_odBoxOk 1
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_70 :
    m8a_09a_odBoxOk 1
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_71 :
    m8a_09a_odBoxOk 1
      ⟨263, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_72 :
    m8a_09a_odBoxOk 1
      ⟨267, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_73 :
    m8a_09a_odBoxOk 1
      ⟨271, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_74 :
    m8a_09a_odBoxOk 1
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_75 :
    m8a_09a_odBoxOk 1
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_76 :
    m8a_09a_odBoxOk 1
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_77 :
    m8a_09a_odBoxOk 1
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_78 :
    m8a_09a_odBoxOk 1
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_79 :
    m8a_09a_odBoxOk 1
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_80 :
    m8a_09a_odBoxOk 1
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_81 :
    m8a_09a_odBoxOk 1
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_82 :
    m8a_09a_odBoxOk 1
      ⟨307, 311, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_83 :
    m8a_09a_odBoxOk 1
      ⟨311, 315, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_84 :
    m8a_09a_odBoxOk 1
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_85 :
    m8a_09a_odBoxOk 1
      ⟨319, 327, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_86 :
    m8a_09a_odBoxOk 1
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_87 :
    m8a_09a_odBoxOk 1
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_88 :
    m8a_09a_odBoxOk 1
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_89 :
    m8a_09a_odBoxOk 1
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_90 :
    m8a_09a_odBoxOk 1
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_91 :
    m8a_09a_odBoxOk 1
      ⟨367, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_92 :
    m8a_09a_odBoxOk 1
      ⟨375, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_93 :
    m8a_09a_odBoxOk 1
      ⟨383, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_94 :
    m8a_09a_odBoxOk 1
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_95 :
    m8a_09a_odBoxOk 1
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_96 :
    m8a_09a_odBoxOk 1
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_97 :
    m8a_09a_odBoxOk 1
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_98 :
    m8a_09a_odBoxOk 1
      ⟨423, 439, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_99 :
    m8a_09a_odBoxOk 1
      ⟨439, 455, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_100 :
    m8a_09a_odBoxOk 1
      ⟨455, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_101 :
    m8a_09a_odBoxOk 1
      ⟨471, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_102 :
    m8a_09a_odBoxOk 1
      ⟨487, 503, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_103 :
    m8a_09a_odBoxOk 1
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_104 :
    m8a_09a_odBoxOk 1
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_105 :
    m8a_09a_odBoxOk 1
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_106 :
    m8a_09a_odBoxOk 1
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_107 :
    m8a_09a_odBoxOk 1
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_108 :
    m8a_09a_odBoxOk 1
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_109 :
    m8a_09a_odBoxOk 1
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_110 :
    m8a_09a_odBoxOk 1
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_111 :
    m8a_09a_odBoxOk 1
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_112 :
    m8a_09a_odBoxOk 1
      ⟨647, 679, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_113 :
    m8a_09a_odBoxOk 1
      ⟨679, 711, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_114 :
    m8a_09a_odBoxOk 1
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_115 :
    m8a_09a_odBoxOk 1
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_116 :
    m8a_09a_odBoxOk 1
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_117 :
    m8a_09a_odBoxOk 1
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_118 :
    m8a_09a_odBoxOk 1
      ⟨839, 871, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_119 :
    m8a_09a_odBoxOk 1
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_120 :
    m8a_09a_odBoxOk 1
      ⟨903, 935, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_121 :
    m8a_09a_odBoxOk 1
      ⟨935, 967, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_122 :
    m8a_09a_odBoxOk 1
      ⟨967, 999, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_123 :
    m8a_09a_odBoxOk 1
      ⟨999, 1031, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_124 :
    m8a_09a_odBoxOk 1
      ⟨1031, 1063, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_125 :
    m8a_09a_odBoxOk 1
      ⟨1063, 1095, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_126 :
    m8a_09a_odBoxOk 1
      ⟨1095, 1159, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_127 :
    m8a_09a_odBoxOk 1
      ⟨1159, 1223, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_128 :
    m8a_09a_odBoxOk 1
      ⟨1223, 1287, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_129 :
    m8a_09a_odBoxOk 1
      ⟨1287, 1351, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_130 :
    m8a_09a_odBoxOk 1
      ⟨1351, 1415, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_131 :
    m8a_09a_odBoxOk 1
      ⟨2830, 2951, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_132 :
    m8a_09a_odBoxOk 1
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_09a_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      241 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      2 1 (m8a_09a_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_59 <|
  hr
private theorem m8a_09a_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      903 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      241 32 (m8a_09a_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_119 <|
  hr
private theorem m8a_09a_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      903 32 m8a_09a_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_09a_od1_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_09a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_09a_pPos m8a_09a_pNeg m8a_09a_pPosCol m8a_09a_pNegCol
      1030 1032 2490 2495 2000 1
      48 1
      2 1 m8a_09a_od1_boxes = true :=
  m8a_09a_od1_ok_s0 <|
  m8a_09a_od1_ok_s1 <|
  m8a_09a_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
