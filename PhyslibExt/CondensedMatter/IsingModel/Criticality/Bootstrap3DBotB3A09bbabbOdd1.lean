/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 1 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od1_0 :
    b3a_09bbabb_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_1 :
    b3a_09bbabb_odBoxOk 1
      ⟨129, 130, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_2 :
    b3a_09bbabb_odBoxOk 1
      ⟨65, 66, 32, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_3 :
    b3a_09bbabb_odBoxOk 1
      ⟨66, 67, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_4 :
    b3a_09bbabb_odBoxOk 1
      ⟨67, 68, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_5 :
    b3a_09bbabb_odBoxOk 1
      ⟨68, 69, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_6 :
    b3a_09bbabb_odBoxOk 1
      ⟨69, 70, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_7 :
    b3a_09bbabb_odBoxOk 1
      ⟨70, 71, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_8 :
    b3a_09bbabb_odBoxOk 1
      ⟨71, 73, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_9 :
    b3a_09bbabb_odBoxOk 1
      ⟨73, 75, 32, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_10 :
    b3a_09bbabb_odBoxOk 1
      ⟨75, 77, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_11 :
    b3a_09bbabb_odBoxOk 1
      ⟨77, 79, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_12 :
    b3a_09bbabb_odBoxOk 1
      ⟨79, 81, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_13 :
    b3a_09bbabb_odBoxOk 1
      ⟨81, 82, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_14 :
    b3a_09bbabb_odBoxOk 1
      ⟨82, 83, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_15 :
    b3a_09bbabb_odBoxOk 1
      ⟨83, 85, 32, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_16 :
    b3a_09bbabb_odBoxOk 1
      ⟨85, 87, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_17 :
    b3a_09bbabb_odBoxOk 1
      ⟨87, 89, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_18 :
    b3a_09bbabb_odBoxOk 1
      ⟨89, 91, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_19 :
    b3a_09bbabb_odBoxOk 1
      ⟨91, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_20 :
    b3a_09bbabb_odBoxOk 1
      ⟨93, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_21 :
    b3a_09bbabb_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_22 :
    b3a_09bbabb_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_23 :
    b3a_09bbabb_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_24 :
    b3a_09bbabb_odBoxOk 1
      ⟨101, 103, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_25 :
    b3a_09bbabb_odBoxOk 1
      ⟨103, 105, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_26 :
    b3a_09bbabb_odBoxOk 1
      ⟨105, 107, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_27 :
    b3a_09bbabb_odBoxOk 1
      ⟨107, 109, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_28 :
    b3a_09bbabb_odBoxOk 1
      ⟨109, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_29 :
    b3a_09bbabb_odBoxOk 1
      ⟨113, 117, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_30 :
    b3a_09bbabb_odBoxOk 1
      ⟨117, 121, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_31 :
    b3a_09bbabb_odBoxOk 1
      ⟨121, 125, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_32 :
    b3a_09bbabb_odBoxOk 1
      ⟨125, 129, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_33 :
    b3a_09bbabb_odBoxOk 1
      ⟨129, 133, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_34 :
    b3a_09bbabb_odBoxOk 1
      ⟨133, 137, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_35 :
    b3a_09bbabb_odBoxOk 1
      ⟨137, 141, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_36 :
    b3a_09bbabb_odBoxOk 1
      ⟨141, 145, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_37 :
    b3a_09bbabb_odBoxOk 1
      ⟨145, 149, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_38 :
    b3a_09bbabb_odBoxOk 1
      ⟨149, 153, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_39 :
    b3a_09bbabb_odBoxOk 1
      ⟨153, 157, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_40 :
    b3a_09bbabb_odBoxOk 1
      ⟨157, 161, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_41 :
    b3a_09bbabb_odBoxOk 1
      ⟨161, 165, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_42 :
    b3a_09bbabb_odBoxOk 1
      ⟨165, 169, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_43 :
    b3a_09bbabb_odBoxOk 1
      ⟨169, 173, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_44 :
    b3a_09bbabb_odBoxOk 1
      ⟨173, 177, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_45 :
    b3a_09bbabb_odBoxOk 1
      ⟨177, 181, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_46 :
    b3a_09bbabb_odBoxOk 1
      ⟨181, 185, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_47 :
    b3a_09bbabb_odBoxOk 1
      ⟨185, 189, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_48 :
    b3a_09bbabb_odBoxOk 1
      ⟨189, 193, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_49 :
    b3a_09bbabb_odBoxOk 1
      ⟨193, 197, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_50 :
    b3a_09bbabb_odBoxOk 1
      ⟨197, 201, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_51 :
    b3a_09bbabb_odBoxOk 1
      ⟨201, 205, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_52 :
    b3a_09bbabb_odBoxOk 1
      ⟨205, 209, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_53 :
    b3a_09bbabb_odBoxOk 1
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_54 :
    b3a_09bbabb_odBoxOk 1
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_55 :
    b3a_09bbabb_odBoxOk 1
      ⟨217, 221, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_56 :
    b3a_09bbabb_odBoxOk 1
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_57 :
    b3a_09bbabb_odBoxOk 1
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_58 :
    b3a_09bbabb_odBoxOk 1
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_59 :
    b3a_09bbabb_odBoxOk 1
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_60 :
    b3a_09bbabb_odBoxOk 1
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_61 :
    b3a_09bbabb_odBoxOk 1
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_62 :
    b3a_09bbabb_odBoxOk 1
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_63 :
    b3a_09bbabb_odBoxOk 1
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_64 :
    b3a_09bbabb_odBoxOk 1
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_65 :
    b3a_09bbabb_odBoxOk 1
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_66 :
    b3a_09bbabb_odBoxOk 1
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_67 :
    b3a_09bbabb_odBoxOk 1
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_68 :
    b3a_09bbabb_odBoxOk 1
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_69 :
    b3a_09bbabb_odBoxOk 1
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_70 :
    b3a_09bbabb_odBoxOk 1
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_71 :
    b3a_09bbabb_odBoxOk 1
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_72 :
    b3a_09bbabb_odBoxOk 1
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_73 :
    b3a_09bbabb_odBoxOk 1
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_74 :
    b3a_09bbabb_odBoxOk 1
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_75 :
    b3a_09bbabb_odBoxOk 1
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_76 :
    b3a_09bbabb_odBoxOk 1
      ⟨301, 305, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_77 :
    b3a_09bbabb_odBoxOk 1
      ⟨305, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_78 :
    b3a_09bbabb_odBoxOk 1
      ⟨309, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_79 :
    b3a_09bbabb_odBoxOk 1
      ⟨317, 325, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_80 :
    b3a_09bbabb_odBoxOk 1
      ⟨325, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_81 :
    b3a_09bbabb_odBoxOk 1
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_82 :
    b3a_09bbabb_odBoxOk 1
      ⟨341, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_83 :
    b3a_09bbabb_odBoxOk 1
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_84 :
    b3a_09bbabb_odBoxOk 1
      ⟨357, 365, 32, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_85 :
    b3a_09bbabb_odBoxOk 1
      ⟨365, 373, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_86 :
    b3a_09bbabb_odBoxOk 1
      ⟨373, 381, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_87 :
    b3a_09bbabb_odBoxOk 1
      ⟨381, 389, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_88 :
    b3a_09bbabb_odBoxOk 1
      ⟨389, 397, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_89 :
    b3a_09bbabb_odBoxOk 1
      ⟨397, 405, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_90 :
    b3a_09bbabb_odBoxOk 1
      ⟨405, 421, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_91 :
    b3a_09bbabb_odBoxOk 1
      ⟨421, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_92 :
    b3a_09bbabb_odBoxOk 1
      ⟨437, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_93 :
    b3a_09bbabb_odBoxOk 1
      ⟨453, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_94 :
    b3a_09bbabb_odBoxOk 1
      ⟨469, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_95 :
    b3a_09bbabb_odBoxOk 1
      ⟨485, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_96 :
    b3a_09bbabb_odBoxOk 1
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_97 :
    b3a_09bbabb_odBoxOk 1
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_98 :
    b3a_09bbabb_odBoxOk 1
      ⟨533, 549, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_99 :
    b3a_09bbabb_odBoxOk 1
      ⟨549, 565, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_100 :
    b3a_09bbabb_odBoxOk 1
      ⟨565, 581, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_101 :
    b3a_09bbabb_odBoxOk 1
      ⟨581, 613, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_102 :
    b3a_09bbabb_odBoxOk 1
      ⟨613, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_103 :
    b3a_09bbabb_odBoxOk 1
      ⟨645, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_104 :
    b3a_09bbabb_odBoxOk 1
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_105 :
    b3a_09bbabb_odBoxOk 1
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_106 :
    b3a_09bbabb_odBoxOk 1
      ⟨741, 773, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_107 :
    b3a_09bbabb_odBoxOk 1
      ⟨773, 805, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_108 :
    b3a_09bbabb_odBoxOk 1
      ⟨805, 837, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_109 :
    b3a_09bbabb_odBoxOk 1
      ⟨837, 869, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_110 :
    b3a_09bbabb_odBoxOk 1
      ⟨869, 901, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_111 :
    b3a_09bbabb_odBoxOk 1
      ⟨901, 933, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_112 :
    b3a_09bbabb_odBoxOk 1
      ⟨933, 997, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_113 :
    b3a_09bbabb_odBoxOk 1
      ⟨997, 1061, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_114 :
    b3a_09bbabb_odBoxOk 1
      ⟨1061, 1125, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_115 :
    b3a_09bbabb_odBoxOk 1
      ⟨1125, 1189, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_116 :
    b3a_09bbabb_odBoxOk 1
      ⟨1189, 1253, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_117 :
    b3a_09bbabb_odBoxOk 1
      ⟨1253, 1317, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_118 :
    b3a_09bbabb_odBoxOk 1
      ⟨1317, 1381, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_119 :
    b3a_09bbabb_odBoxOk 1
      ⟨1381, 1445, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_120 :
    b3a_09bbabb_odBoxOk 1
      ⟨1445, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      237 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      2 1 (b3a_09bbabb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_59 <|
  hr
private theorem b3a_09bbabb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      1445 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      237 32 (b3a_09bbabb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_119 <|
  hr
private theorem b3a_09bbabb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      1445 32 b3a_09bbabb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od1_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09bbabb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 1
      48 1
      2 1 b3a_09bbabb_od1_boxes = true :=
  b3a_09bbabb_od1_ok_s0 <|
  b3a_09bbabb_od1_ok_s1 <|
  b3a_09bbabb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
