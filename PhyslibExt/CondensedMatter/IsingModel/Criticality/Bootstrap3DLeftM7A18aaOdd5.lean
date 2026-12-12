/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18aaCore

/-!
# Mixed Odd Chunk 5 for `[0.5135,0.51425]x[1.2,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7a_18aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18aa_od5_0 :
    m7a_18aa_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_1 :
    m7a_18aa_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_2 :
    m7a_18aa_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_3 :
    m7a_18aa_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_4 :
    m7a_18aa_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_5 :
    m7a_18aa_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_6 :
    m7a_18aa_odBoxOk 5
      ⟨204, 205, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_7 :
    m7a_18aa_odBoxOk 5
      ⟨205, 206, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_8 :
    m7a_18aa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_9 :
    m7a_18aa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_10 :
    m7a_18aa_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_11 :
    m7a_18aa_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_12 :
    m7a_18aa_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_13 :
    m7a_18aa_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_14 :
    m7a_18aa_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_15 :
    m7a_18aa_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_16 :
    m7a_18aa_odBoxOk 5
      ⟨210, 211, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_17 :
    m7a_18aa_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_18 :
    m7a_18aa_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_19 :
    m7a_18aa_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_20 :
    m7a_18aa_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_21 :
    m7a_18aa_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_22 :
    m7a_18aa_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_23 :
    m7a_18aa_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_24 :
    m7a_18aa_odBoxOk 5
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_25 :
    m7a_18aa_odBoxOk 5
      ⟨219, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_26 :
    m7a_18aa_odBoxOk 5
      ⟨221, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_27 :
    m7a_18aa_odBoxOk 5
      ⟨223, 225, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_28 :
    m7a_18aa_odBoxOk 5
      ⟨225, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_29 :
    m7a_18aa_odBoxOk 5
      ⟨227, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_30 :
    m7a_18aa_odBoxOk 5
      ⟨229, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_31 :
    m7a_18aa_odBoxOk 5
      ⟨231, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_32 :
    m7a_18aa_odBoxOk 5
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_33 :
    m7a_18aa_odBoxOk 5
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_34 :
    m7a_18aa_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_35 :
    m7a_18aa_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_36 :
    m7a_18aa_odBoxOk 5
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_37 :
    m7a_18aa_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_38 :
    m7a_18aa_odBoxOk 5
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_39 :
    m7a_18aa_odBoxOk 5
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_40 :
    m7a_18aa_odBoxOk 5
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_41 :
    m7a_18aa_odBoxOk 5
      ⟨251, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_42 :
    m7a_18aa_odBoxOk 5
      ⟨253, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_43 :
    m7a_18aa_odBoxOk 5
      ⟨255, 257, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_44 :
    m7a_18aa_odBoxOk 5
      ⟨257, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_45 :
    m7a_18aa_odBoxOk 5
      ⟨259, 261, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_46 :
    m7a_18aa_odBoxOk 5
      ⟨261, 263, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_47 :
    m7a_18aa_odBoxOk 5
      ⟨263, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_48 :
    m7a_18aa_odBoxOk 5
      ⟨265, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_49 :
    m7a_18aa_odBoxOk 5
      ⟨267, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_50 :
    m7a_18aa_odBoxOk 5
      ⟨269, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_51 :
    m7a_18aa_odBoxOk 5
      ⟨271, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_52 :
    m7a_18aa_odBoxOk 5
      ⟨273, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_53 :
    m7a_18aa_odBoxOk 5
      ⟨275, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_54 :
    m7a_18aa_odBoxOk 5
      ⟨277, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_55 :
    m7a_18aa_odBoxOk 5
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_56 :
    m7a_18aa_odBoxOk 5
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_57 :
    m7a_18aa_odBoxOk 5
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_58 :
    m7a_18aa_odBoxOk 5
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_59 :
    m7a_18aa_odBoxOk 5
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_60 :
    m7a_18aa_odBoxOk 5
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_61 :
    m7a_18aa_odBoxOk 5
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_62 :
    m7a_18aa_odBoxOk 5
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_63 :
    m7a_18aa_odBoxOk 5
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_64 :
    m7a_18aa_odBoxOk 5
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_65 :
    m7a_18aa_odBoxOk 5
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_66 :
    m7a_18aa_odBoxOk 5
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_67 :
    m7a_18aa_odBoxOk 5
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_68 :
    m7a_18aa_odBoxOk 5
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_69 :
    m7a_18aa_odBoxOk 5
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_70 :
    m7a_18aa_odBoxOk 5
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_71 :
    m7a_18aa_odBoxOk 5
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_72 :
    m7a_18aa_odBoxOk 5
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_73 :
    m7a_18aa_odBoxOk 5
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_74 :
    m7a_18aa_odBoxOk 5
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_75 :
    m7a_18aa_odBoxOk 5
      ⟨343, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_76 :
    m7a_18aa_odBoxOk 5
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_77 :
    m7a_18aa_odBoxOk 5
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_78 :
    m7a_18aa_odBoxOk 5
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_79 :
    m7a_18aa_odBoxOk 5
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_80 :
    m7a_18aa_odBoxOk 5
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_81 :
    m7a_18aa_odBoxOk 5
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_82 :
    m7a_18aa_odBoxOk 5
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_83 :
    m7a_18aa_odBoxOk 5
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_84 :
    m7a_18aa_odBoxOk 5
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_85 :
    m7a_18aa_odBoxOk 5
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_86 :
    m7a_18aa_odBoxOk 5
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_87 :
    m7a_18aa_odBoxOk 5
      ⟨439, 455, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_88 :
    m7a_18aa_odBoxOk 5
      ⟨455, 471, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_89 :
    m7a_18aa_odBoxOk 5
      ⟨471, 487, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_90 :
    m7a_18aa_odBoxOk 5
      ⟨487, 503, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_91 :
    m7a_18aa_odBoxOk 5
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_92 :
    m7a_18aa_odBoxOk 5
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_93 :
    m7a_18aa_odBoxOk 5
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_94 :
    m7a_18aa_odBoxOk 5
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_95 :
    m7a_18aa_odBoxOk 5
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_96 :
    m7a_18aa_odBoxOk 5
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_97 :
    m7a_18aa_odBoxOk 5
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_98 :
    m7a_18aa_odBoxOk 5
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_99 :
    m7a_18aa_odBoxOk 5
      ⟨631, 663, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_100 :
    m7a_18aa_odBoxOk 5
      ⟨663, 695, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_101 :
    m7a_18aa_odBoxOk 5
      ⟨695, 727, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_102 :
    m7a_18aa_odBoxOk 5
      ⟨727, 759, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_103 :
    m7a_18aa_odBoxOk 5
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_104 :
    m7a_18aa_odBoxOk 5
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_105 :
    m7a_18aa_odBoxOk 5
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_106 :
    m7a_18aa_odBoxOk 5
      ⟨855, 887, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_107 :
    m7a_18aa_odBoxOk 5
      ⟨887, 919, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_108 :
    m7a_18aa_odBoxOk 5
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_109 :
    m7a_18aa_odBoxOk 5
      ⟨951, 983, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_110 :
    m7a_18aa_odBoxOk 5
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_111 :
    m7a_18aa_odBoxOk 5
      ⟨1015, 1079, 32, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_112 :
    m7a_18aa_odBoxOk 5
      ⟨1079, 1143, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_113 :
    m7a_18aa_odBoxOk 5
      ⟨1143, 1207, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_114 :
    m7a_18aa_odBoxOk 5
      ⟨1207, 1271, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_115 :
    m7a_18aa_odBoxOk 5
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_116 :
    m7a_18aa_odBoxOk 5
      ⟨1335, 1399, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_117 :
    m7a_18aa_odBoxOk 5
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_118 :
    m7a_18aa_odBoxOk 5
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18aa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aa_pPos m7a_18aa_pNeg m7a_18aa_pPosCol m7a_18aa_pNegCol
      2054 2057 4800 4810 4000 5
      48 1
      289 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aa_pPos m7a_18aa_pNeg m7a_18aa_pPosCol m7a_18aa_pNegCol
      2054 2057 4800 4810 4000 5
      48 1
      6 1 (m7a_18aa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_59 <|
  hr
private theorem m7a_18aa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aa_pPos m7a_18aa_pNeg m7a_18aa_pPosCol m7a_18aa_pNegCol
      2054 2057 4800 4810 4000 5
      48 1
      289 32 m7a_18aa_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18aa_od5_118 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18aa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18aa_pPos m7a_18aa_pNeg m7a_18aa_pPosCol m7a_18aa_pNegCol
      2054 2057 4800 4810 4000 5
      48 1
      6 1 m7a_18aa_od5_boxes = true :=
  m7a_18aa_od5_ok_s0 <|
  m7a_18aa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
