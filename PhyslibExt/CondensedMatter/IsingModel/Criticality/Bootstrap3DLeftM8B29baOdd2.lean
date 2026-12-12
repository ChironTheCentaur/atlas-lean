/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B29baCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.517]x[1.3475,1.34875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8b_29ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_29ba_od2_0 :
    m8b_29ba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_1 :
    m8b_29ba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_2 :
    m8b_29ba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_3 :
    m8b_29ba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_4 :
    m8b_29ba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_5 :
    m8b_29ba_odBoxOk 2
      ⟨54, 55, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_6 :
    m8b_29ba_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_7 :
    m8b_29ba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_8 :
    m8b_29ba_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_9 :
    m8b_29ba_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_10 :
    m8b_29ba_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_11 :
    m8b_29ba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_12 :
    m8b_29ba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_13 :
    m8b_29ba_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_14 :
    m8b_29ba_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_15 :
    m8b_29ba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_16 :
    m8b_29ba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_17 :
    m8b_29ba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_18 :
    m8b_29ba_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_19 :
    m8b_29ba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_20 :
    m8b_29ba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_21 :
    m8b_29ba_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_22 :
    m8b_29ba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_23 :
    m8b_29ba_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_24 :
    m8b_29ba_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_25 :
    m8b_29ba_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_26 :
    m8b_29ba_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_27 :
    m8b_29ba_odBoxOk 2
      ⟨243, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_28 :
    m8b_29ba_odBoxOk 2
      ⟨245, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_29 :
    m8b_29ba_odBoxOk 2
      ⟨247, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_30 :
    m8b_29ba_odBoxOk 2
      ⟨249, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_31 :
    m8b_29ba_odBoxOk 2
      ⟨251, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_32 :
    m8b_29ba_odBoxOk 2
      ⟨253, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_33 :
    m8b_29ba_odBoxOk 2
      ⟨255, 257, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_34 :
    m8b_29ba_odBoxOk 2
      ⟨257, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_35 :
    m8b_29ba_odBoxOk 2
      ⟨259, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_36 :
    m8b_29ba_odBoxOk 2
      ⟨261, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_37 :
    m8b_29ba_odBoxOk 2
      ⟨263, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_38 :
    m8b_29ba_odBoxOk 2
      ⟨265, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_39 :
    m8b_29ba_odBoxOk 2
      ⟨267, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_40 :
    m8b_29ba_odBoxOk 2
      ⟨269, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_41 :
    m8b_29ba_odBoxOk 2
      ⟨271, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_42 :
    m8b_29ba_odBoxOk 2
      ⟨273, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_43 :
    m8b_29ba_odBoxOk 2
      ⟨275, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_44 :
    m8b_29ba_odBoxOk 2
      ⟨277, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_45 :
    m8b_29ba_odBoxOk 2
      ⟨279, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_46 :
    m8b_29ba_odBoxOk 2
      ⟨281, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_47 :
    m8b_29ba_odBoxOk 2
      ⟨283, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_48 :
    m8b_29ba_odBoxOk 2
      ⟨285, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_49 :
    m8b_29ba_odBoxOk 2
      ⟨287, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_50 :
    m8b_29ba_odBoxOk 2
      ⟨289, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_51 :
    m8b_29ba_odBoxOk 2
      ⟨291, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_52 :
    m8b_29ba_odBoxOk 2
      ⟨293, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_53 :
    m8b_29ba_odBoxOk 2
      ⟨295, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_54 :
    m8b_29ba_odBoxOk 2
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_55 :
    m8b_29ba_odBoxOk 2
      ⟨299, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_56 :
    m8b_29ba_odBoxOk 2
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_57 :
    m8b_29ba_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_58 :
    m8b_29ba_odBoxOk 2
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_59 :
    m8b_29ba_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_60 :
    m8b_29ba_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_61 :
    m8b_29ba_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_62 :
    m8b_29ba_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_63 :
    m8b_29ba_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_64 :
    m8b_29ba_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_65 :
    m8b_29ba_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_66 :
    m8b_29ba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_67 :
    m8b_29ba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_68 :
    m8b_29ba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_69 :
    m8b_29ba_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_70 :
    m8b_29ba_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_71 :
    m8b_29ba_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_72 :
    m8b_29ba_odBoxOk 2
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_73 :
    m8b_29ba_odBoxOk 2
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_74 :
    m8b_29ba_odBoxOk 2
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_75 :
    m8b_29ba_odBoxOk 2
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_76 :
    m8b_29ba_odBoxOk 2
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_77 :
    m8b_29ba_odBoxOk 2
      ⟨343, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_78 :
    m8b_29ba_odBoxOk 2
      ⟨345, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_79 :
    m8b_29ba_odBoxOk 2
      ⟨347, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_80 :
    m8b_29ba_odBoxOk 2
      ⟨349, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_81 :
    m8b_29ba_odBoxOk 2
      ⟨351, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_82 :
    m8b_29ba_odBoxOk 2
      ⟨355, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_83 :
    m8b_29ba_odBoxOk 2
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_84 :
    m8b_29ba_odBoxOk 2
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_85 :
    m8b_29ba_odBoxOk 2
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_86 :
    m8b_29ba_odBoxOk 2
      ⟨371, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_87 :
    m8b_29ba_odBoxOk 2
      ⟨375, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_88 :
    m8b_29ba_odBoxOk 2
      ⟨379, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_89 :
    m8b_29ba_odBoxOk 2
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_90 :
    m8b_29ba_odBoxOk 2
      ⟨387, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_91 :
    m8b_29ba_odBoxOk 2
      ⟨391, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_92 :
    m8b_29ba_odBoxOk 2
      ⟨395, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_93 :
    m8b_29ba_odBoxOk 2
      ⟨399, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_94 :
    m8b_29ba_odBoxOk 2
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_95 :
    m8b_29ba_odBoxOk 2
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_96 :
    m8b_29ba_odBoxOk 2
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_97 :
    m8b_29ba_odBoxOk 2
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_98 :
    m8b_29ba_odBoxOk 2
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_99 :
    m8b_29ba_odBoxOk 2
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_100 :
    m8b_29ba_odBoxOk 2
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_101 :
    m8b_29ba_odBoxOk 2
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_102 :
    m8b_29ba_odBoxOk 2
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_103 :
    m8b_29ba_odBoxOk 2
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_104 :
    m8b_29ba_odBoxOk 2
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_105 :
    m8b_29ba_odBoxOk 2
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_106 :
    m8b_29ba_odBoxOk 2
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_107 :
    m8b_29ba_odBoxOk 2
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_108 :
    m8b_29ba_odBoxOk 2
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_109 :
    m8b_29ba_odBoxOk 2
      ⟨463, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_110 :
    m8b_29ba_odBoxOk 2
      ⟨467, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_111 :
    m8b_29ba_odBoxOk 2
      ⟨471, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_112 :
    m8b_29ba_odBoxOk 2
      ⟨475, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_113 :
    m8b_29ba_odBoxOk 2
      ⟨479, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_114 :
    m8b_29ba_odBoxOk 2
      ⟨483, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_115 :
    m8b_29ba_odBoxOk 2
      ⟨487, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_116 :
    m8b_29ba_odBoxOk 2
      ⟨491, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_117 :
    m8b_29ba_odBoxOk 2
      ⟨495, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_118 :
    m8b_29ba_odBoxOk 2
      ⟨499, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_119 :
    m8b_29ba_odBoxOk 2
      ⟨503, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_120 :
    m8b_29ba_odBoxOk 2
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_121 :
    m8b_29ba_odBoxOk 2
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_122 :
    m8b_29ba_odBoxOk 2
      ⟨515, 519, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_123 :
    m8b_29ba_odBoxOk 2
      ⟨519, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_124 :
    m8b_29ba_odBoxOk 2
      ⟨523, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_125 :
    m8b_29ba_odBoxOk 2
      ⟨527, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_126 :
    m8b_29ba_odBoxOk 2
      ⟨531, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_127 :
    m8b_29ba_odBoxOk 2
      ⟨535, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_128 :
    m8b_29ba_odBoxOk 2
      ⟨539, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_129 :
    m8b_29ba_odBoxOk 2
      ⟨543, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_130 :
    m8b_29ba_odBoxOk 2
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_131 :
    m8b_29ba_odBoxOk 2
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_132 :
    m8b_29ba_odBoxOk 2
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_133 :
    m8b_29ba_odBoxOk 2
      ⟨559, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_134 :
    m8b_29ba_odBoxOk 2
      ⟨567, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_135 :
    m8b_29ba_odBoxOk 2
      ⟨575, 583, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_136 :
    m8b_29ba_odBoxOk 2
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_137 :
    m8b_29ba_odBoxOk 2
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_138 :
    m8b_29ba_odBoxOk 2
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_139 :
    m8b_29ba_odBoxOk 2
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_140 :
    m8b_29ba_odBoxOk 2
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_141 :
    m8b_29ba_odBoxOk 2
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_142 :
    m8b_29ba_odBoxOk 2
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_143 :
    m8b_29ba_odBoxOk 2
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_144 :
    m8b_29ba_odBoxOk 2
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_145 :
    m8b_29ba_odBoxOk 2
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_146 :
    m8b_29ba_odBoxOk 2
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_147 :
    m8b_29ba_odBoxOk 2
      ⟨671, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_148 :
    m8b_29ba_odBoxOk 2
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_149 :
    m8b_29ba_odBoxOk 2
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_150 :
    m8b_29ba_odBoxOk 2
      ⟨695, 703, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_151 :
    m8b_29ba_odBoxOk 2
      ⟨703, 711, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_152 :
    m8b_29ba_odBoxOk 2
      ⟨711, 719, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_153 :
    m8b_29ba_odBoxOk 2
      ⟨719, 727, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_154 :
    m8b_29ba_odBoxOk 2
      ⟨727, 735, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_155 :
    m8b_29ba_odBoxOk 2
      ⟨735, 743, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_156 :
    m8b_29ba_odBoxOk 2
      ⟨743, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_157 :
    m8b_29ba_odBoxOk 2
      ⟨759, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_158 :
    m8b_29ba_odBoxOk 2
      ⟨775, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_159 :
    m8b_29ba_odBoxOk 2
      ⟨791, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_160 :
    m8b_29ba_odBoxOk 2
      ⟨807, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_161 :
    m8b_29ba_odBoxOk 2
      ⟨823, 839, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_162 :
    m8b_29ba_odBoxOk 2
      ⟨839, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_163 :
    m8b_29ba_odBoxOk 2
      ⟨855, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_164 :
    m8b_29ba_odBoxOk 2
      ⟨871, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_165 :
    m8b_29ba_odBoxOk 2
      ⟨887, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_166 :
    m8b_29ba_odBoxOk 2
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_167 :
    m8b_29ba_odBoxOk 2
      ⟨919, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_168 :
    m8b_29ba_odBoxOk 2
      ⟨935, 951, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_169 :
    m8b_29ba_odBoxOk 2
      ⟨951, 967, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_170 :
    m8b_29ba_odBoxOk 2
      ⟨967, 983, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_171 :
    m8b_29ba_odBoxOk 2
      ⟨983, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_172 :
    m8b_29ba_odBoxOk 2
      ⟨999, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_173 :
    m8b_29ba_odBoxOk 2
      ⟨1015, 1047, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_174 :
    m8b_29ba_odBoxOk 2
      ⟨1047, 1079, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_175 :
    m8b_29ba_odBoxOk 2
      ⟨1079, 1111, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_176 :
    m8b_29ba_odBoxOk 2
      ⟨1111, 1143, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_177 :
    m8b_29ba_odBoxOk 2
      ⟨1143, 1175, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_178 :
    m8b_29ba_odBoxOk 2
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_179 :
    m8b_29ba_odBoxOk 2
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_180 :
    m8b_29ba_odBoxOk 2
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_181 :
    m8b_29ba_odBoxOk 2
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_182 :
    m8b_29ba_odBoxOk 2
      ⟨1303, 1335, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_183 :
    m8b_29ba_odBoxOk 2
      ⟨1335, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_184 :
    m8b_29ba_odBoxOk 2
      ⟨1367, 1399, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_185 :
    m8b_29ba_odBoxOk 2
      ⟨1399, 1431, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_186 :
    m8b_29ba_odBoxOk 2
      ⟨1431, 1463, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_187 :
    m8b_29ba_odBoxOk 2
      ⟨1463, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_188 :
    m8b_29ba_odBoxOk 2
      ⟨1495, 1559, 64, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_189 :
    m8b_29ba_odBoxOk 2
      ⟨1559, 1623, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_190 :
    m8b_29ba_odBoxOk 2
      ⟨1623, 1687, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_191 :
    m8b_29ba_odBoxOk 2
      ⟨1687, 1751, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_192 :
    m8b_29ba_odBoxOk 2
      ⟨1751, 1815, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_193 :
    m8b_29ba_odBoxOk 2
      ⟨1815, 1879, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_194 :
    m8b_29ba_odBoxOk 2
      ⟨1879, 1943, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_195 :
    m8b_29ba_odBoxOk 2
      ⟨1943, 2007, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_196 :
    m8b_29ba_odBoxOk 2
      ⟨2007, 2071, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_197 :
    m8b_29ba_odBoxOk 2
      ⟨2071, 2135, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_198 :
    m8b_29ba_odBoxOk 2
      ⟨2135, 2199, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_199 :
    m8b_29ba_odBoxOk 2
      ⟨2199, 2263, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_200 :
    m8b_29ba_odBoxOk 2
      ⟨2263, 2327, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_201 :
    m8b_29ba_odBoxOk 2
      ⟨2327, 2391, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_202 :
    m8b_29ba_odBoxOk 2
      ⟨2391, 2455, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_203 :
    m8b_29ba_odBoxOk 2
      ⟨2455, 2583, 64, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_204 :
    m8b_29ba_odBoxOk 2
      ⟨2583, 2711, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_205 :
    m8b_29ba_odBoxOk 2
      ⟨2711, 2839, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_206 :
    m8b_29ba_odBoxOk 2
      ⟨5678, 5911, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_207 :
    m8b_29ba_odBoxOk 2
      ⟨5911, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      309 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      3 1 (m8b_29ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_59 <|
  hr
private theorem m8b_29ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      507 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      309 64 (m8b_29ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_119 <|
  hr
private theorem m8b_29ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      1239 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      507 64 (m8b_29ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_179 <|
  hr
private theorem m8b_29ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      1239 64 m8b_29ba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od2_207 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_29ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 2
      48 1
      3 1 m8b_29ba_od2_boxes = true :=
  m8b_29ba_od2_ok_s0 <|
  m8b_29ba_od2_ok_s1 <|
  m8b_29ba_od2_ok_s2 <|
  m8b_29ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
