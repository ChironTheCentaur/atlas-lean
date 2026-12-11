/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA05bbCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.374844,1.375625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aba_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_05bb_od5_0 :
    m9aba_05bb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_1 :
    m9aba_05bb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_2 :
    m9aba_05bb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_3 :
    m9aba_05bb_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_4 :
    m9aba_05bb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_5 :
    m9aba_05bb_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_6 :
    m9aba_05bb_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_7 :
    m9aba_05bb_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_8 :
    m9aba_05bb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_9 :
    m9aba_05bb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_10 :
    m9aba_05bb_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_11 :
    m9aba_05bb_odBoxOk 5
      ⟨406, 407, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_12 :
    m9aba_05bb_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_13 :
    m9aba_05bb_odBoxOk 5
      ⟨408, 409, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_14 :
    m9aba_05bb_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_15 :
    m9aba_05bb_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_16 :
    m9aba_05bb_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_17 :
    m9aba_05bb_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_18 :
    m9aba_05bb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_19 :
    m9aba_05bb_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_20 :
    m9aba_05bb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_21 :
    m9aba_05bb_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_22 :
    m9aba_05bb_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_23 :
    m9aba_05bb_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_24 :
    m9aba_05bb_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_25 :
    m9aba_05bb_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_26 :
    m9aba_05bb_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_27 :
    m9aba_05bb_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_28 :
    m9aba_05bb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_29 :
    m9aba_05bb_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_30 :
    m9aba_05bb_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_31 :
    m9aba_05bb_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_32 :
    m9aba_05bb_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_33 :
    m9aba_05bb_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_34 :
    m9aba_05bb_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_35 :
    m9aba_05bb_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_36 :
    m9aba_05bb_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_37 :
    m9aba_05bb_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_38 :
    m9aba_05bb_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_39 :
    m9aba_05bb_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_40 :
    m9aba_05bb_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_41 :
    m9aba_05bb_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_42 :
    m9aba_05bb_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_43 :
    m9aba_05bb_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_44 :
    m9aba_05bb_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_45 :
    m9aba_05bb_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_46 :
    m9aba_05bb_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_47 :
    m9aba_05bb_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_48 :
    m9aba_05bb_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_49 :
    m9aba_05bb_odBoxOk 5
      ⟨444, 445, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_50 :
    m9aba_05bb_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_51 :
    m9aba_05bb_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_52 :
    m9aba_05bb_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_53 :
    m9aba_05bb_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_54 :
    m9aba_05bb_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_55 :
    m9aba_05bb_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_56 :
    m9aba_05bb_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_57 :
    m9aba_05bb_odBoxOk 5
      ⟨897, 898, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_58 :
    m9aba_05bb_odBoxOk 5
      ⟨898, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_59 :
    m9aba_05bb_odBoxOk 5
      ⟨899, 900, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_60 :
    m9aba_05bb_odBoxOk 5
      ⟨900, 901, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_61 :
    m9aba_05bb_odBoxOk 5
      ⟨901, 902, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_62 :
    m9aba_05bb_odBoxOk 5
      ⟨902, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_63 :
    m9aba_05bb_odBoxOk 5
      ⟨903, 904, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_64 :
    m9aba_05bb_odBoxOk 5
      ⟨452, 453, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_65 :
    m9aba_05bb_odBoxOk 5
      ⟨453, 454, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_66 :
    m9aba_05bb_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_67 :
    m9aba_05bb_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_68 :
    m9aba_05bb_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_69 :
    m9aba_05bb_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_70 :
    m9aba_05bb_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_71 :
    m9aba_05bb_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_72 :
    m9aba_05bb_odBoxOk 5
      ⟨230, 231, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_73 :
    m9aba_05bb_odBoxOk 5
      ⟨231, 232, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_74 :
    m9aba_05bb_odBoxOk 5
      ⟨232, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_75 :
    m9aba_05bb_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_76 :
    m9aba_05bb_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_77 :
    m9aba_05bb_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_78 :
    m9aba_05bb_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_79 :
    m9aba_05bb_odBoxOk 5
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_80 :
    m9aba_05bb_odBoxOk 5
      ⟨119, 120, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_81 :
    m9aba_05bb_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_82 :
    m9aba_05bb_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_83 :
    m9aba_05bb_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_84 :
    m9aba_05bb_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_85 :
    m9aba_05bb_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_86 :
    m9aba_05bb_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_87 :
    m9aba_05bb_odBoxOk 5
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_88 :
    m9aba_05bb_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_89 :
    m9aba_05bb_odBoxOk 5
      ⟨128, 129, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_90 :
    m9aba_05bb_odBoxOk 5
      ⟨129, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_91 :
    m9aba_05bb_odBoxOk 5
      ⟨131, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_92 :
    m9aba_05bb_odBoxOk 5
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_93 :
    m9aba_05bb_odBoxOk 5
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_94 :
    m9aba_05bb_odBoxOk 5
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_95 :
    m9aba_05bb_odBoxOk 5
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_96 :
    m9aba_05bb_odBoxOk 5
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_97 :
    m9aba_05bb_odBoxOk 5
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_98 :
    m9aba_05bb_odBoxOk 5
      ⟨145, 147, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_99 :
    m9aba_05bb_odBoxOk 5
      ⟨147, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_100 :
    m9aba_05bb_odBoxOk 5
      ⟨149, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_101 :
    m9aba_05bb_odBoxOk 5
      ⟨151, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_102 :
    m9aba_05bb_odBoxOk 5
      ⟨153, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_103 :
    m9aba_05bb_odBoxOk 5
      ⟨157, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_104 :
    m9aba_05bb_odBoxOk 5
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_105 :
    m9aba_05bb_odBoxOk 5
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_106 :
    m9aba_05bb_odBoxOk 5
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_107 :
    m9aba_05bb_odBoxOk 5
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_108 :
    m9aba_05bb_odBoxOk 5
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_109 :
    m9aba_05bb_odBoxOk 5
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_110 :
    m9aba_05bb_odBoxOk 5
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_111 :
    m9aba_05bb_odBoxOk 5
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_112 :
    m9aba_05bb_odBoxOk 5
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_113 :
    m9aba_05bb_odBoxOk 5
      ⟨197, 201, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_114 :
    m9aba_05bb_odBoxOk 5
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_115 :
    m9aba_05bb_odBoxOk 5
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_116 :
    m9aba_05bb_odBoxOk 5
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_117 :
    m9aba_05bb_odBoxOk 5
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_118 :
    m9aba_05bb_odBoxOk 5
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_119 :
    m9aba_05bb_odBoxOk 5
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_120 :
    m9aba_05bb_odBoxOk 5
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_121 :
    m9aba_05bb_odBoxOk 5
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_122 :
    m9aba_05bb_odBoxOk 5
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_123 :
    m9aba_05bb_odBoxOk 5
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_124 :
    m9aba_05bb_odBoxOk 5
      ⟨245, 253, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_125 :
    m9aba_05bb_odBoxOk 5
      ⟨253, 261, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_126 :
    m9aba_05bb_odBoxOk 5
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_127 :
    m9aba_05bb_odBoxOk 5
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_128 :
    m9aba_05bb_odBoxOk 5
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_129 :
    m9aba_05bb_odBoxOk 5
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_130 :
    m9aba_05bb_odBoxOk 5
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_131 :
    m9aba_05bb_odBoxOk 5
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_132 :
    m9aba_05bb_odBoxOk 5
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_133 :
    m9aba_05bb_odBoxOk 5
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_134 :
    m9aba_05bb_odBoxOk 5
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_135 :
    m9aba_05bb_odBoxOk 5
      ⟨333, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_136 :
    m9aba_05bb_odBoxOk 5
      ⟨341, 349, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_137 :
    m9aba_05bb_odBoxOk 5
      ⟨349, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_138 :
    m9aba_05bb_odBoxOk 5
      ⟨357, 373, 16, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_139 :
    m9aba_05bb_odBoxOk 5
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_140 :
    m9aba_05bb_odBoxOk 5
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_141 :
    m9aba_05bb_odBoxOk 5
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_142 :
    m9aba_05bb_odBoxOk 5
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_143 :
    m9aba_05bb_odBoxOk 5
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_144 :
    m9aba_05bb_odBoxOk 5
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_145 :
    m9aba_05bb_odBoxOk 5
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_146 :
    m9aba_05bb_odBoxOk 5
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_147 :
    m9aba_05bb_odBoxOk 5
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_148 :
    m9aba_05bb_odBoxOk 5
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_149 :
    m9aba_05bb_odBoxOk 5
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_150 :
    m9aba_05bb_odBoxOk 5
      ⟨549, 581, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_151 :
    m9aba_05bb_odBoxOk 5
      ⟨581, 613, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_152 :
    m9aba_05bb_odBoxOk 5
      ⟨613, 645, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_153 :
    m9aba_05bb_odBoxOk 5
      ⟨645, 677, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_154 :
    m9aba_05bb_odBoxOk 5
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_155 :
    m9aba_05bb_odBoxOk 5
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_156 :
    m9aba_05bb_odBoxOk 5
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      900 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      6 1 (m9aba_05bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_59 <|
  hr
private theorem m9aba_05bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      225 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      900 128 (m9aba_05bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_119 <|
  hr
private theorem m9aba_05bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      225 16 m9aba_05bb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05bb_od5_156 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_05bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05bb_pPos m9aba_05bb_pNeg m9aba_05bb_pPosCol m9aba_05bb_pNegCol
      16528 16544 43995 44020 32000 5
      48 1
      6 1 m9aba_05bb_od5_boxes = true :=
  m9aba_05bb_od5_ok_s0 <|
  m9aba_05bb_od5_ok_s1 <|
  m9aba_05bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
