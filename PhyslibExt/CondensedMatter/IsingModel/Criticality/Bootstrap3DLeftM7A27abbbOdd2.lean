/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A27abbbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.24625,1.2475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_27abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_27abbb_od2_0 :
    m7a_27abbb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_1 :
    m7a_27abbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_2 :
    m7a_27abbb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_3 :
    m7a_27abbb_odBoxOk 2
      ⟨51, 52, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_4 :
    m7a_27abbb_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_5 :
    m7a_27abbb_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_6 :
    m7a_27abbb_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_7 :
    m7a_27abbb_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_8 :
    m7a_27abbb_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_9 :
    m7a_27abbb_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_10 :
    m7a_27abbb_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_11 :
    m7a_27abbb_odBoxOk 2
      ⟨438, 439, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_12 :
    m7a_27abbb_odBoxOk 2
      ⟨439, 440, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_13 :
    m7a_27abbb_odBoxOk 2
      ⟨440, 441, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_14 :
    m7a_27abbb_odBoxOk 2
      ⟨441, 442, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_15 :
    m7a_27abbb_odBoxOk 2
      ⟨884, 885, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_16 :
    m7a_27abbb_odBoxOk 2
      ⟨885, 886, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_17 :
    m7a_27abbb_odBoxOk 2
      ⟨443, 444, 128, 45, 18, 5, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_18 :
    m7a_27abbb_odBoxOk 2
      ⟨444, 445, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_19 :
    m7a_27abbb_odBoxOk 2
      ⟨445, 446, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_20 :
    m7a_27abbb_odBoxOk 2
      ⟨446, 447, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_21 :
    m7a_27abbb_odBoxOk 2
      ⟨447, 449, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_22 :
    m7a_27abbb_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_23 :
    m7a_27abbb_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_24 :
    m7a_27abbb_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_25 :
    m7a_27abbb_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_26 :
    m7a_27abbb_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_27 :
    m7a_27abbb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_28 :
    m7a_27abbb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_29 :
    m7a_27abbb_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_30 :
    m7a_27abbb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_31 :
    m7a_27abbb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_32 :
    m7a_27abbb_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_33 :
    m7a_27abbb_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_34 :
    m7a_27abbb_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_35 :
    m7a_27abbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_36 :
    m7a_27abbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_37 :
    m7a_27abbb_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_38 :
    m7a_27abbb_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_39 :
    m7a_27abbb_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_40 :
    m7a_27abbb_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_41 :
    m7a_27abbb_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_42 :
    m7a_27abbb_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_43 :
    m7a_27abbb_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_44 :
    m7a_27abbb_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_45 :
    m7a_27abbb_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_46 :
    m7a_27abbb_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_47 :
    m7a_27abbb_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_48 :
    m7a_27abbb_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_49 :
    m7a_27abbb_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_50 :
    m7a_27abbb_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_51 :
    m7a_27abbb_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_52 :
    m7a_27abbb_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_53 :
    m7a_27abbb_odBoxOk 2
      ⟨137, 138, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_54 :
    m7a_27abbb_odBoxOk 2
      ⟨138, 139, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_55 :
    m7a_27abbb_odBoxOk 2
      ⟨139, 140, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_56 :
    m7a_27abbb_odBoxOk 2
      ⟨140, 141, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_57 :
    m7a_27abbb_odBoxOk 2
      ⟨141, 142, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_58 :
    m7a_27abbb_odBoxOk 2
      ⟨142, 143, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_59 :
    m7a_27abbb_odBoxOk 2
      ⟨143, 144, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_60 :
    m7a_27abbb_odBoxOk 2
      ⟨144, 145, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_61 :
    m7a_27abbb_odBoxOk 2
      ⟨145, 146, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_62 :
    m7a_27abbb_odBoxOk 2
      ⟨146, 147, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_63 :
    m7a_27abbb_odBoxOk 2
      ⟨147, 148, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_64 :
    m7a_27abbb_odBoxOk 2
      ⟨148, 149, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_65 :
    m7a_27abbb_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_66 :
    m7a_27abbb_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_67 :
    m7a_27abbb_odBoxOk 2
      ⟨151, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_68 :
    m7a_27abbb_odBoxOk 2
      ⟨153, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_69 :
    m7a_27abbb_odBoxOk 2
      ⟨155, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_70 :
    m7a_27abbb_odBoxOk 2
      ⟨157, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_71 :
    m7a_27abbb_odBoxOk 2
      ⟨159, 161, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_72 :
    m7a_27abbb_odBoxOk 2
      ⟨161, 163, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_73 :
    m7a_27abbb_odBoxOk 2
      ⟨163, 165, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_74 :
    m7a_27abbb_odBoxOk 2
      ⟨165, 167, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_75 :
    m7a_27abbb_odBoxOk 2
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_76 :
    m7a_27abbb_odBoxOk 2
      ⟨169, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_77 :
    m7a_27abbb_odBoxOk 2
      ⟨173, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_78 :
    m7a_27abbb_odBoxOk 2
      ⟨177, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_79 :
    m7a_27abbb_odBoxOk 2
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_80 :
    m7a_27abbb_odBoxOk 2
      ⟨185, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_81 :
    m7a_27abbb_odBoxOk 2
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_82 :
    m7a_27abbb_odBoxOk 2
      ⟨193, 197, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_83 :
    m7a_27abbb_odBoxOk 2
      ⟨197, 201, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_84 :
    m7a_27abbb_odBoxOk 2
      ⟨201, 205, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_85 :
    m7a_27abbb_odBoxOk 2
      ⟨205, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_86 :
    m7a_27abbb_odBoxOk 2
      ⟨213, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_87 :
    m7a_27abbb_odBoxOk 2
      ⟨221, 229, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_88 :
    m7a_27abbb_odBoxOk 2
      ⟨229, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_89 :
    m7a_27abbb_odBoxOk 2
      ⟨237, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_90 :
    m7a_27abbb_odBoxOk 2
      ⟨245, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_91 :
    m7a_27abbb_odBoxOk 2
      ⟨253, 261, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_92 :
    m7a_27abbb_odBoxOk 2
      ⟨261, 269, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_93 :
    m7a_27abbb_odBoxOk 2
      ⟨269, 277, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_94 :
    m7a_27abbb_odBoxOk 2
      ⟨277, 285, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_95 :
    m7a_27abbb_odBoxOk 2
      ⟨285, 293, 32, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_96 :
    m7a_27abbb_odBoxOk 2
      ⟨293, 301, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_97 :
    m7a_27abbb_odBoxOk 2
      ⟨301, 309, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_98 :
    m7a_27abbb_odBoxOk 2
      ⟨309, 317, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_99 :
    m7a_27abbb_odBoxOk 2
      ⟨317, 333, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_100 :
    m7a_27abbb_odBoxOk 2
      ⟨333, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_101 :
    m7a_27abbb_odBoxOk 2
      ⟨349, 365, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_102 :
    m7a_27abbb_odBoxOk 2
      ⟨365, 381, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_103 :
    m7a_27abbb_odBoxOk 2
      ⟨381, 397, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_104 :
    m7a_27abbb_odBoxOk 2
      ⟨397, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_105 :
    m7a_27abbb_odBoxOk 2
      ⟨413, 429, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_106 :
    m7a_27abbb_odBoxOk 2
      ⟨429, 445, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_107 :
    m7a_27abbb_odBoxOk 2
      ⟨445, 461, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_108 :
    m7a_27abbb_odBoxOk 2
      ⟨461, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_109 :
    m7a_27abbb_odBoxOk 2
      ⟨477, 493, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_110 :
    m7a_27abbb_odBoxOk 2
      ⟨493, 509, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_111 :
    m7a_27abbb_odBoxOk 2
      ⟨509, 525, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_112 :
    m7a_27abbb_odBoxOk 2
      ⟨525, 557, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_113 :
    m7a_27abbb_odBoxOk 2
      ⟨557, 589, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_114 :
    m7a_27abbb_odBoxOk 2
      ⟨589, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_115 :
    m7a_27abbb_odBoxOk 2
      ⟨621, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_116 :
    m7a_27abbb_odBoxOk 2
      ⟨653, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_117 :
    m7a_27abbb_odBoxOk 2
      ⟨685, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_118 :
    m7a_27abbb_odBoxOk 2
      ⟨717, 749, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_119 :
    m7a_27abbb_odBoxOk 2
      ⟨749, 781, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_120 :
    m7a_27abbb_odBoxOk 2
      ⟨781, 813, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_121 :
    m7a_27abbb_odBoxOk 2
      ⟨813, 845, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_122 :
    m7a_27abbb_odBoxOk 2
      ⟨845, 877, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_123 :
    m7a_27abbb_odBoxOk 2
      ⟨877, 941, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_124 :
    m7a_27abbb_odBoxOk 2
      ⟨941, 1005, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_125 :
    m7a_27abbb_odBoxOk 2
      ⟨1005, 1069, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_126 :
    m7a_27abbb_odBoxOk 2
      ⟨1069, 1133, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_127 :
    m7a_27abbb_odBoxOk 2
      ⟨1133, 1197, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_128 :
    m7a_27abbb_odBoxOk 2
      ⟨1197, 1261, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_129 :
    m7a_27abbb_odBoxOk 2
      ⟨1261, 1325, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_130 :
    m7a_27abbb_odBoxOk 2
      ⟨1325, 1389, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_131 :
    m7a_27abbb_odBoxOk 2
      ⟨1389, 1453, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_132 :
    m7a_27abbb_odBoxOk 2
      ⟨1453, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_27abbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      144 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      3 1 (m7a_27abbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_59 <|
  hr
private theorem m7a_27abbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      781 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      144 32 (m7a_27abbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_119 <|
  hr
private theorem m7a_27abbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      781 32 m7a_27abbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_27abbb_od2_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_27abbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_27abbb_pPos m7a_27abbb_pNeg m7a_27abbb_pPosCol m7a_27abbb_pNegCol
      4117 4120 9970 9980 8000 2
      48 1
      3 1 m7a_27abbb_od2_boxes = true :=
  m7a_27abbb_od2_ok_s0 <|
  m7a_27abbb_od2_ok_s1 <|
  m7a_27abbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
