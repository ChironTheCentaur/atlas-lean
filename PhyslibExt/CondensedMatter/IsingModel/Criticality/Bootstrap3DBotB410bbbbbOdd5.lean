/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od5_0 :
    b4_10bbbbb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_1 :
    b4_10bbbbb_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_2 :
    b4_10bbbbb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_3 :
    b4_10bbbbb_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_4 :
    b4_10bbbbb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_5 :
    b4_10bbbbb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_6 :
    b4_10bbbbb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_7 :
    b4_10bbbbb_odBoxOk 5
      ⟨402, 403, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_8 :
    b4_10bbbbb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_9 :
    b4_10bbbbb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_10 :
    b4_10bbbbb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_11 :
    b4_10bbbbb_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_12 :
    b4_10bbbbb_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_13 :
    b4_10bbbbb_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_14 :
    b4_10bbbbb_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_15 :
    b4_10bbbbb_odBoxOk 5
      ⟨410, 411, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_16 :
    b4_10bbbbb_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_17 :
    b4_10bbbbb_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_18 :
    b4_10bbbbb_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_19 :
    b4_10bbbbb_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_20 :
    b4_10bbbbb_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_21 :
    b4_10bbbbb_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_22 :
    b4_10bbbbb_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_23 :
    b4_10bbbbb_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_24 :
    b4_10bbbbb_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_25 :
    b4_10bbbbb_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_26 :
    b4_10bbbbb_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_27 :
    b4_10bbbbb_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_28 :
    b4_10bbbbb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_29 :
    b4_10bbbbb_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_30 :
    b4_10bbbbb_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_31 :
    b4_10bbbbb_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_32 :
    b4_10bbbbb_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_33 :
    b4_10bbbbb_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_34 :
    b4_10bbbbb_odBoxOk 5
      ⟨429, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_35 :
    b4_10bbbbb_odBoxOk 5
      ⟨431, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_36 :
    b4_10bbbbb_odBoxOk 5
      ⟨433, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_37 :
    b4_10bbbbb_odBoxOk 5
      ⟨435, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_38 :
    b4_10bbbbb_odBoxOk 5
      ⟨437, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_39 :
    b4_10bbbbb_odBoxOk 5
      ⟨439, 441, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_40 :
    b4_10bbbbb_odBoxOk 5
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_41 :
    b4_10bbbbb_odBoxOk 5
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_42 :
    b4_10bbbbb_odBoxOk 5
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_43 :
    b4_10bbbbb_odBoxOk 5
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_44 :
    b4_10bbbbb_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_45 :
    b4_10bbbbb_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_46 :
    b4_10bbbbb_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_47 :
    b4_10bbbbb_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_48 :
    b4_10bbbbb_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_49 :
    b4_10bbbbb_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_50 :
    b4_10bbbbb_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_51 :
    b4_10bbbbb_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_52 :
    b4_10bbbbb_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_53 :
    b4_10bbbbb_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_54 :
    b4_10bbbbb_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_55 :
    b4_10bbbbb_odBoxOk 5
      ⟨456, 457, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_56 :
    b4_10bbbbb_odBoxOk 5
      ⟨457, 458, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_57 :
    b4_10bbbbb_odBoxOk 5
      ⟨458, 459, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_58 :
    b4_10bbbbb_odBoxOk 5
      ⟨459, 460, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_59 :
    b4_10bbbbb_odBoxOk 5
      ⟨460, 461, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_60 :
    b4_10bbbbb_odBoxOk 5
      ⟨461, 462, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_61 :
    b4_10bbbbb_odBoxOk 5
      ⟨462, 463, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_62 :
    b4_10bbbbb_odBoxOk 5
      ⟨463, 464, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_63 :
    b4_10bbbbb_odBoxOk 5
      ⟨464, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_64 :
    b4_10bbbbb_odBoxOk 5
      ⟨465, 466, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_65 :
    b4_10bbbbb_odBoxOk 5
      ⟨466, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_66 :
    b4_10bbbbb_odBoxOk 5
      ⟨467, 468, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_67 :
    b4_10bbbbb_odBoxOk 5
      ⟨468, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_68 :
    b4_10bbbbb_odBoxOk 5
      ⟨469, 470, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_69 :
    b4_10bbbbb_odBoxOk 5
      ⟨470, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_70 :
    b4_10bbbbb_odBoxOk 5
      ⟨471, 472, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_71 :
    b4_10bbbbb_odBoxOk 5
      ⟨236, 237, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_72 :
    b4_10bbbbb_odBoxOk 5
      ⟨237, 238, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_73 :
    b4_10bbbbb_odBoxOk 5
      ⟨238, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_74 :
    b4_10bbbbb_odBoxOk 5
      ⟨239, 240, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_75 :
    b4_10bbbbb_odBoxOk 5
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_76 :
    b4_10bbbbb_odBoxOk 5
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_77 :
    b4_10bbbbb_odBoxOk 5
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_78 :
    b4_10bbbbb_odBoxOk 5
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_79 :
    b4_10bbbbb_odBoxOk 5
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_80 :
    b4_10bbbbb_odBoxOk 5
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_81 :
    b4_10bbbbb_odBoxOk 5
      ⟨123, 124, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_82 :
    b4_10bbbbb_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_83 :
    b4_10bbbbb_odBoxOk 5
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_84 :
    b4_10bbbbb_odBoxOk 5
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_85 :
    b4_10bbbbb_odBoxOk 5
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_86 :
    b4_10bbbbb_odBoxOk 5
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_87 :
    b4_10bbbbb_odBoxOk 5
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_88 :
    b4_10bbbbb_odBoxOk 5
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_89 :
    b4_10bbbbb_odBoxOk 5
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_90 :
    b4_10bbbbb_odBoxOk 5
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_91 :
    b4_10bbbbb_odBoxOk 5
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_92 :
    b4_10bbbbb_odBoxOk 5
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_93 :
    b4_10bbbbb_odBoxOk 5
      ⟨135, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_94 :
    b4_10bbbbb_odBoxOk 5
      ⟨137, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_95 :
    b4_10bbbbb_odBoxOk 5
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_96 :
    b4_10bbbbb_odBoxOk 5
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_97 :
    b4_10bbbbb_odBoxOk 5
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_98 :
    b4_10bbbbb_odBoxOk 5
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_99 :
    b4_10bbbbb_odBoxOk 5
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_100 :
    b4_10bbbbb_odBoxOk 5
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_101 :
    b4_10bbbbb_odBoxOk 5
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_102 :
    b4_10bbbbb_odBoxOk 5
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_103 :
    b4_10bbbbb_odBoxOk 5
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_104 :
    b4_10bbbbb_odBoxOk 5
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_105 :
    b4_10bbbbb_odBoxOk 5
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_106 :
    b4_10bbbbb_odBoxOk 5
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_107 :
    b4_10bbbbb_odBoxOk 5
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_108 :
    b4_10bbbbb_odBoxOk 5
      ⟨165, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_109 :
    b4_10bbbbb_odBoxOk 5
      ⟨169, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_110 :
    b4_10bbbbb_odBoxOk 5
      ⟨173, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_111 :
    b4_10bbbbb_odBoxOk 5
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_112 :
    b4_10bbbbb_odBoxOk 5
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_113 :
    b4_10bbbbb_odBoxOk 5
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_114 :
    b4_10bbbbb_odBoxOk 5
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_115 :
    b4_10bbbbb_odBoxOk 5
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_116 :
    b4_10bbbbb_odBoxOk 5
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_117 :
    b4_10bbbbb_odBoxOk 5
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_118 :
    b4_10bbbbb_odBoxOk 5
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_119 :
    b4_10bbbbb_odBoxOk 5
      ⟨209, 213, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_120 :
    b4_10bbbbb_odBoxOk 5
      ⟨213, 217, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_121 :
    b4_10bbbbb_odBoxOk 5
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_122 :
    b4_10bbbbb_odBoxOk 5
      ⟨221, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_123 :
    b4_10bbbbb_odBoxOk 5
      ⟨225, 229, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_124 :
    b4_10bbbbb_odBoxOk 5
      ⟨229, 237, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_125 :
    b4_10bbbbb_odBoxOk 5
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_126 :
    b4_10bbbbb_odBoxOk 5
      ⟨245, 253, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_127 :
    b4_10bbbbb_odBoxOk 5
      ⟨253, 261, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_128 :
    b4_10bbbbb_odBoxOk 5
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_129 :
    b4_10bbbbb_odBoxOk 5
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_130 :
    b4_10bbbbb_odBoxOk 5
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_131 :
    b4_10bbbbb_odBoxOk 5
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_132 :
    b4_10bbbbb_odBoxOk 5
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_133 :
    b4_10bbbbb_odBoxOk 5
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_134 :
    b4_10bbbbb_odBoxOk 5
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_135 :
    b4_10bbbbb_odBoxOk 5
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_136 :
    b4_10bbbbb_odBoxOk 5
      ⟨325, 341, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_137 :
    b4_10bbbbb_odBoxOk 5
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_138 :
    b4_10bbbbb_odBoxOk 5
      ⟨357, 373, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_139 :
    b4_10bbbbb_odBoxOk 5
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_140 :
    b4_10bbbbb_odBoxOk 5
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_141 :
    b4_10bbbbb_odBoxOk 5
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_142 :
    b4_10bbbbb_odBoxOk 5
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_143 :
    b4_10bbbbb_odBoxOk 5
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_144 :
    b4_10bbbbb_odBoxOk 5
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_145 :
    b4_10bbbbb_odBoxOk 5
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_146 :
    b4_10bbbbb_odBoxOk 5
      ⟨485, 517, 16, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_147 :
    b4_10bbbbb_odBoxOk 5
      ⟨517, 549, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_148 :
    b4_10bbbbb_odBoxOk 5
      ⟨549, 581, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_149 :
    b4_10bbbbb_odBoxOk 5
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_150 :
    b4_10bbbbb_odBoxOk 5
      ⟨613, 645, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_151 :
    b4_10bbbbb_odBoxOk 5
      ⟨645, 677, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_152 :
    b4_10bbbbb_odBoxOk 5
      ⟨677, 709, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_153 :
    b4_10bbbbb_odBoxOk 5
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_154 :
    b4_10bbbbb_odBoxOk 5
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      461 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      6 1 (b4_10bbbbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_59 <|
  hr
private theorem b4_10bbbbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      213 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      461 64 (b4_10bbbbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_119 <|
  hr
private theorem b4_10bbbbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      213 16 b4_10bbbbb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od5_154 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 5
      48 1
      6 1 b4_10bbbbb_od5_boxes = true :=
  b4_10bbbbb_od5_ok_s0 <|
  b4_10bbbbb_od5_ok_s1 <|
  b4_10bbbbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
