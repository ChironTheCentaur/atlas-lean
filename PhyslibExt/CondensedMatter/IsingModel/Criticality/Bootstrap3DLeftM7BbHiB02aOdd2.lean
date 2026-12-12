/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02aCore

/-!
# Mixed Odd Chunk 2 for `[0.512,0.5135]x[1.37625,1.378125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbhb_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02a_od2_0 :
    m7bbhb_02a_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_1 :
    m7bbhb_02a_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_2 :
    m7bbhb_02a_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_3 :
    m7bbhb_02a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_4 :
    m7bbhb_02a_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_5 :
    m7bbhb_02a_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_6 :
    m7bbhb_02a_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_7 :
    m7bbhb_02a_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_8 :
    m7bbhb_02a_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_9 :
    m7bbhb_02a_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_10 :
    m7bbhb_02a_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_11 :
    m7bbhb_02a_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_12 :
    m7bbhb_02a_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_13 :
    m7bbhb_02a_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_14 :
    m7bbhb_02a_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_15 :
    m7bbhb_02a_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_16 :
    m7bbhb_02a_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_17 :
    m7bbhb_02a_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_18 :
    m7bbhb_02a_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_19 :
    m7bbhb_02a_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_20 :
    m7bbhb_02a_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_21 :
    m7bbhb_02a_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_22 :
    m7bbhb_02a_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_23 :
    m7bbhb_02a_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_24 :
    m7bbhb_02a_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_25 :
    m7bbhb_02a_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_26 :
    m7bbhb_02a_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_27 :
    m7bbhb_02a_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_28 :
    m7bbhb_02a_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_29 :
    m7bbhb_02a_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_30 :
    m7bbhb_02a_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_31 :
    m7bbhb_02a_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_32 :
    m7bbhb_02a_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_33 :
    m7bbhb_02a_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_34 :
    m7bbhb_02a_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_35 :
    m7bbhb_02a_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_36 :
    m7bbhb_02a_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_37 :
    m7bbhb_02a_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_38 :
    m7bbhb_02a_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_39 :
    m7bbhb_02a_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_40 :
    m7bbhb_02a_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_41 :
    m7bbhb_02a_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_42 :
    m7bbhb_02a_odBoxOk 2
      ⟨260, 261, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_43 :
    m7bbhb_02a_odBoxOk 2
      ⟨261, 262, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_44 :
    m7bbhb_02a_odBoxOk 2
      ⟨262, 263, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_45 :
    m7bbhb_02a_odBoxOk 2
      ⟨263, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_46 :
    m7bbhb_02a_odBoxOk 2
      ⟨265, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_47 :
    m7bbhb_02a_odBoxOk 2
      ⟨267, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_48 :
    m7bbhb_02a_odBoxOk 2
      ⟨269, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_49 :
    m7bbhb_02a_odBoxOk 2
      ⟨271, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_50 :
    m7bbhb_02a_odBoxOk 2
      ⟨273, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_51 :
    m7bbhb_02a_odBoxOk 2
      ⟨275, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_52 :
    m7bbhb_02a_odBoxOk 2
      ⟨277, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_53 :
    m7bbhb_02a_odBoxOk 2
      ⟨279, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_54 :
    m7bbhb_02a_odBoxOk 2
      ⟨281, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_55 :
    m7bbhb_02a_odBoxOk 2
      ⟨283, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_56 :
    m7bbhb_02a_odBoxOk 2
      ⟨285, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_57 :
    m7bbhb_02a_odBoxOk 2
      ⟨287, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_58 :
    m7bbhb_02a_odBoxOk 2
      ⟨289, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_59 :
    m7bbhb_02a_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_60 :
    m7bbhb_02a_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_61 :
    m7bbhb_02a_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_62 :
    m7bbhb_02a_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_63 :
    m7bbhb_02a_odBoxOk 2
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_64 :
    m7bbhb_02a_odBoxOk 2
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_65 :
    m7bbhb_02a_odBoxOk 2
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_66 :
    m7bbhb_02a_odBoxOk 2
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_67 :
    m7bbhb_02a_odBoxOk 2
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_68 :
    m7bbhb_02a_odBoxOk 2
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_69 :
    m7bbhb_02a_odBoxOk 2
      ⟨311, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_70 :
    m7bbhb_02a_odBoxOk 2
      ⟨313, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_71 :
    m7bbhb_02a_odBoxOk 2
      ⟨315, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_72 :
    m7bbhb_02a_odBoxOk 2
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_73 :
    m7bbhb_02a_odBoxOk 2
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_74 :
    m7bbhb_02a_odBoxOk 2
      ⟨327, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_75 :
    m7bbhb_02a_odBoxOk 2
      ⟨331, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_76 :
    m7bbhb_02a_odBoxOk 2
      ⟨335, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_77 :
    m7bbhb_02a_odBoxOk 2
      ⟨339, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_78 :
    m7bbhb_02a_odBoxOk 2
      ⟨343, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_79 :
    m7bbhb_02a_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_80 :
    m7bbhb_02a_odBoxOk 2
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_81 :
    m7bbhb_02a_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_82 :
    m7bbhb_02a_odBoxOk 2
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_83 :
    m7bbhb_02a_odBoxOk 2
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_84 :
    m7bbhb_02a_odBoxOk 2
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_85 :
    m7bbhb_02a_odBoxOk 2
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_86 :
    m7bbhb_02a_odBoxOk 2
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_87 :
    m7bbhb_02a_odBoxOk 2
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_88 :
    m7bbhb_02a_odBoxOk 2
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_89 :
    m7bbhb_02a_odBoxOk 2
      ⟨387, 391, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_90 :
    m7bbhb_02a_odBoxOk 2
      ⟨391, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_91 :
    m7bbhb_02a_odBoxOk 2
      ⟨395, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_92 :
    m7bbhb_02a_odBoxOk 2
      ⟨399, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_93 :
    m7bbhb_02a_odBoxOk 2
      ⟨407, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_94 :
    m7bbhb_02a_odBoxOk 2
      ⟨415, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_95 :
    m7bbhb_02a_odBoxOk 2
      ⟨423, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_96 :
    m7bbhb_02a_odBoxOk 2
      ⟨431, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_97 :
    m7bbhb_02a_odBoxOk 2
      ⟨439, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_98 :
    m7bbhb_02a_odBoxOk 2
      ⟨447, 455, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_99 :
    m7bbhb_02a_odBoxOk 2
      ⟨455, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_100 :
    m7bbhb_02a_odBoxOk 2
      ⟨463, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_101 :
    m7bbhb_02a_odBoxOk 2
      ⟨471, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_102 :
    m7bbhb_02a_odBoxOk 2
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_103 :
    m7bbhb_02a_odBoxOk 2
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_104 :
    m7bbhb_02a_odBoxOk 2
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_105 :
    m7bbhb_02a_odBoxOk 2
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_106 :
    m7bbhb_02a_odBoxOk 2
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_107 :
    m7bbhb_02a_odBoxOk 2
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_108 :
    m7bbhb_02a_odBoxOk 2
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_109 :
    m7bbhb_02a_odBoxOk 2
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_110 :
    m7bbhb_02a_odBoxOk 2
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_111 :
    m7bbhb_02a_odBoxOk 2
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_112 :
    m7bbhb_02a_odBoxOk 2
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_113 :
    m7bbhb_02a_odBoxOk 2
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_114 :
    m7bbhb_02a_odBoxOk 2
      ⟨575, 583, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_115 :
    m7bbhb_02a_odBoxOk 2
      ⟨583, 591, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_116 :
    m7bbhb_02a_odBoxOk 2
      ⟨591, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_117 :
    m7bbhb_02a_odBoxOk 2
      ⟨607, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_118 :
    m7bbhb_02a_odBoxOk 2
      ⟨623, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_119 :
    m7bbhb_02a_odBoxOk 2
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_120 :
    m7bbhb_02a_odBoxOk 2
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_121 :
    m7bbhb_02a_odBoxOk 2
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_122 :
    m7bbhb_02a_odBoxOk 2
      ⟨687, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_123 :
    m7bbhb_02a_odBoxOk 2
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_124 :
    m7bbhb_02a_odBoxOk 2
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_125 :
    m7bbhb_02a_odBoxOk 2
      ⟨735, 751, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_126 :
    m7bbhb_02a_odBoxOk 2
      ⟨751, 767, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_127 :
    m7bbhb_02a_odBoxOk 2
      ⟨767, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_128 :
    m7bbhb_02a_odBoxOk 2
      ⟨783, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_129 :
    m7bbhb_02a_odBoxOk 2
      ⟨799, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_130 :
    m7bbhb_02a_odBoxOk 2
      ⟨815, 831, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_131 :
    m7bbhb_02a_odBoxOk 2
      ⟨831, 847, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_132 :
    m7bbhb_02a_odBoxOk 2
      ⟨847, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_133 :
    m7bbhb_02a_odBoxOk 2
      ⟨863, 895, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_134 :
    m7bbhb_02a_odBoxOk 2
      ⟨895, 927, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_135 :
    m7bbhb_02a_odBoxOk 2
      ⟨927, 959, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_136 :
    m7bbhb_02a_odBoxOk 2
      ⟨959, 991, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_137 :
    m7bbhb_02a_odBoxOk 2
      ⟨991, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_138 :
    m7bbhb_02a_odBoxOk 2
      ⟨1023, 1055, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_139 :
    m7bbhb_02a_odBoxOk 2
      ⟨1055, 1087, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_140 :
    m7bbhb_02a_odBoxOk 2
      ⟨1087, 1119, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_141 :
    m7bbhb_02a_odBoxOk 2
      ⟨1119, 1151, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_142 :
    m7bbhb_02a_odBoxOk 2
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_143 :
    m7bbhb_02a_odBoxOk 2
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_144 :
    m7bbhb_02a_odBoxOk 2
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_145 :
    m7bbhb_02a_odBoxOk 2
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_146 :
    m7bbhb_02a_odBoxOk 2
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_147 :
    m7bbhb_02a_odBoxOk 2
      ⟨1311, 1375, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_148 :
    m7bbhb_02a_odBoxOk 2
      ⟨1375, 1439, 64, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_149 :
    m7bbhb_02a_odBoxOk 2
      ⟨1439, 1503, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_150 :
    m7bbhb_02a_odBoxOk 2
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_151 :
    m7bbhb_02a_odBoxOk 2
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_152 :
    m7bbhb_02a_odBoxOk 2
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_153 :
    m7bbhb_02a_odBoxOk 2
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_154 :
    m7bbhb_02a_odBoxOk 2
      ⟨1759, 1823, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_155 :
    m7bbhb_02a_odBoxOk 2
      ⟨1823, 1887, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_156 :
    m7bbhb_02a_odBoxOk 2
      ⟨1887, 1951, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_157 :
    m7bbhb_02a_odBoxOk 2
      ⟨1951, 2015, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_158 :
    m7bbhb_02a_odBoxOk 2
      ⟨2015, 2079, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_159 :
    m7bbhb_02a_odBoxOk 2
      ⟨2079, 2143, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_160 :
    m7bbhb_02a_odBoxOk 2
      ⟨2143, 2207, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_161 :
    m7bbhb_02a_odBoxOk 2
      ⟨2207, 2335, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_162 :
    m7bbhb_02a_odBoxOk 2
      ⟨2335, 2463, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_163 :
    m7bbhb_02a_odBoxOk 2
      ⟨2463, 2591, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_164 :
    m7bbhb_02a_odBoxOk 2
      ⟨2591, 2719, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_165 :
    m7bbhb_02a_odBoxOk 2
      ⟨2719, 2847, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_166 :
    m7bbhb_02a_odBoxOk 2
      ⟨5694, 5919, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_167 :
    m7bbhb_02a_odBoxOk 2
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      293 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      3 1 (m7bbhb_02a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_59 <|
  hr
private theorem m7bbhb_02a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      655 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      293 64 (m7bbhb_02a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_119 <|
  hr
private theorem m7bbhb_02a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      655 64 m7bbhb_02a_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02a_od2_167 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_02a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02a_pPos m7bbhb_02a_pNeg m7bbhb_02a_pPosCol m7bbhb_02a_pNegCol
      4096 4108 11010 11025 8000 2
      48 1
      3 1 m7bbhb_02a_od2_boxes = true :=
  m7bbhb_02a_od2_ok_s0 <|
  m7bbhb_02a_od2_ok_s1 <|
  m7bbhb_02a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
