/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10abbCore

/-!
# Mixed Even Chunk 2 for `[0.51425,0.515]x[1.350937,1.351875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bblo_10abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10abb_ev4_0 :
    m7bblo_10abb_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_1 :
    m7bblo_10abb_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_2 :
    m7bblo_10abb_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_3 :
    m7bblo_10abb_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_4 :
    m7bblo_10abb_evBoxOk 4 ⟨327, 329, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_5 :
    m7bblo_10abb_evBoxOk 4 ⟨329, 331, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_6 :
    m7bblo_10abb_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_7 :
    m7bblo_10abb_evBoxOk 4 ⟨333, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_8 :
    m7bblo_10abb_evBoxOk 4 ⟨335, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_9 :
    m7bblo_10abb_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_10 :
    m7bblo_10abb_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_11 :
    m7bblo_10abb_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_12 :
    m7bblo_10abb_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_13 :
    m7bblo_10abb_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_14 :
    m7bblo_10abb_evBoxOk 4 ⟨342, 343, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_15 :
    m7bblo_10abb_evBoxOk 4 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_16 :
    m7bblo_10abb_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_17 :
    m7bblo_10abb_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_18 :
    m7bblo_10abb_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_19 :
    m7bblo_10abb_evBoxOk 4 ⟨691, 692, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_20 :
    m7bblo_10abb_evBoxOk 4 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_21 :
    m7bblo_10abb_evBoxOk 4 ⟨693, 694, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_22 :
    m7bblo_10abb_evBoxOk 4 ⟨694, 695, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_23 :
    m7bblo_10abb_evBoxOk 4 ⟨695, 696, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_24 :
    m7bblo_10abb_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_25 :
    m7bblo_10abb_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_26 :
    m7bblo_10abb_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_27 :
    m7bblo_10abb_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_28 :
    m7bblo_10abb_evBoxOk 4 ⟨350, 351, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_29 :
    m7bblo_10abb_evBoxOk 4 ⟨351, 352, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_30 :
    m7bblo_10abb_evBoxOk 4 ⟨352, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_31 :
    m7bblo_10abb_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_32 :
    m7bblo_10abb_evBoxOk 4 ⟨354, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_33 :
    m7bblo_10abb_evBoxOk 4 ⟨355, 356, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_34 :
    m7bblo_10abb_evBoxOk 4 ⟨356, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_35 :
    m7bblo_10abb_evBoxOk 4 ⟨357, 358, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_36 :
    m7bblo_10abb_evBoxOk 4 ⟨358, 359, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_37 :
    m7bblo_10abb_evBoxOk 4 ⟨359, 360, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_38 :
    m7bblo_10abb_evBoxOk 4 ⟨180, 181, 32, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_39 :
    m7bblo_10abb_evBoxOk 4 ⟨181, 182, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_40 :
    m7bblo_10abb_evBoxOk 4 ⟨182, 183, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_41 :
    m7bblo_10abb_evBoxOk 4 ⟨183, 184, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_42 :
    m7bblo_10abb_evBoxOk 4 ⟨184, 185, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_43 :
    m7bblo_10abb_evBoxOk 4 ⟨185, 186, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_44 :
    m7bblo_10abb_evBoxOk 4 ⟨186, 187, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_45 :
    m7bblo_10abb_evBoxOk 4 ⟨187, 188, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_46 :
    m7bblo_10abb_evBoxOk 4 ⟨188, 189, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_47 :
    m7bblo_10abb_evBoxOk 4 ⟨189, 190, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_48 :
    m7bblo_10abb_evBoxOk 4 ⟨190, 191, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_49 :
    m7bblo_10abb_evBoxOk 4 ⟨191, 192, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_50 :
    m7bblo_10abb_evBoxOk 4 ⟨192, 193, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_51 :
    m7bblo_10abb_evBoxOk 4 ⟨193, 194, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_52 :
    m7bblo_10abb_evBoxOk 4 ⟨194, 195, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_53 :
    m7bblo_10abb_evBoxOk 4 ⟨195, 196, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_54 :
    m7bblo_10abb_evBoxOk 4 ⟨196, 197, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_55 :
    m7bblo_10abb_evBoxOk 4 ⟨197, 198, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_56 :
    m7bblo_10abb_evBoxOk 4 ⟨198, 199, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_57 :
    m7bblo_10abb_evBoxOk 4 ⟨199, 200, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_58 :
    m7bblo_10abb_evBoxOk 4 ⟨200, 201, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_59 :
    m7bblo_10abb_evBoxOk 4 ⟨201, 202, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_60 :
    m7bblo_10abb_evBoxOk 4 ⟨202, 203, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_61 :
    m7bblo_10abb_evBoxOk 4 ⟨203, 204, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_62 :
    m7bblo_10abb_evBoxOk 4 ⟨204, 205, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_63 :
    m7bblo_10abb_evBoxOk 4 ⟨205, 206, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_64 :
    m7bblo_10abb_evBoxOk 4 ⟨206, 207, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_65 :
    m7bblo_10abb_evBoxOk 4 ⟨207, 208, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_66 :
    m7bblo_10abb_evBoxOk 4 ⟨208, 209, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_67 :
    m7bblo_10abb_evBoxOk 4 ⟨209, 210, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_68 :
    m7bblo_10abb_evBoxOk 4 ⟨210, 211, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_69 :
    m7bblo_10abb_evBoxOk 4 ⟨211, 212, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_70 :
    m7bblo_10abb_evBoxOk 4 ⟨212, 213, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_71 :
    m7bblo_10abb_evBoxOk 4 ⟨213, 214, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_72 :
    m7bblo_10abb_evBoxOk 4 ⟨214, 215, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_73 :
    m7bblo_10abb_evBoxOk 4 ⟨215, 216, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_74 :
    m7bblo_10abb_evBoxOk 4 ⟨216, 217, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_75 :
    m7bblo_10abb_evBoxOk 4 ⟨217, 218, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_76 :
    m7bblo_10abb_evBoxOk 4 ⟨218, 219, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_77 :
    m7bblo_10abb_evBoxOk 4 ⟨219, 220, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_78 :
    m7bblo_10abb_evBoxOk 4 ⟨220, 221, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_79 :
    m7bblo_10abb_evBoxOk 4 ⟨221, 222, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_80 :
    m7bblo_10abb_evBoxOk 4 ⟨444, 445, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_81 :
    m7bblo_10abb_evBoxOk 4 ⟨445, 446, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_82 :
    m7bblo_10abb_evBoxOk 4 ⟨446, 447, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_83 :
    m7bblo_10abb_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_84 :
    m7bblo_10abb_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_85 :
    m7bblo_10abb_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_86 :
    m7bblo_10abb_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_87 :
    m7bblo_10abb_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_88 :
    m7bblo_10abb_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_89 :
    m7bblo_10abb_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_90 :
    m7bblo_10abb_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_91 :
    m7bblo_10abb_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_92 :
    m7bblo_10abb_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_93 :
    m7bblo_10abb_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_94 :
    m7bblo_10abb_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_95 :
    m7bblo_10abb_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_96 :
    m7bblo_10abb_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_97 :
    m7bblo_10abb_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_98 :
    m7bblo_10abb_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_99 :
    m7bblo_10abb_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_100 :
    m7bblo_10abb_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_101 :
    m7bblo_10abb_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_102 :
    m7bblo_10abb_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_103 :
    m7bblo_10abb_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_104 :
    m7bblo_10abb_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_105 :
    m7bblo_10abb_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_106 :
    m7bblo_10abb_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_107 :
    m7bblo_10abb_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_108 :
    m7bblo_10abb_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_109 :
    m7bblo_10abb_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_110 :
    m7bblo_10abb_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_111 :
    m7bblo_10abb_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_112 :
    m7bblo_10abb_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_113 :
    m7bblo_10abb_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_114 :
    m7bblo_10abb_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_115 :
    m7bblo_10abb_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_116 :
    m7bblo_10abb_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_117 :
    m7bblo_10abb_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_118 :
    m7bblo_10abb_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_119 :
    m7bblo_10abb_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_120 :
    m7bblo_10abb_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_121 :
    m7bblo_10abb_evBoxOk 4 ⟨485, 486, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_122 :
    m7bblo_10abb_evBoxOk 4 ⟨486, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_123 :
    m7bblo_10abb_evBoxOk 4 ⟨487, 488, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_124 :
    m7bblo_10abb_evBoxOk 4 ⟨488, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_125 :
    m7bblo_10abb_evBoxOk 4 ⟨489, 490, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_126 :
    m7bblo_10abb_evBoxOk 4 ⟨490, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_127 :
    m7bblo_10abb_evBoxOk 4 ⟨491, 492, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_128 :
    m7bblo_10abb_evBoxOk 4 ⟨492, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_129 :
    m7bblo_10abb_evBoxOk 4 ⟨493, 495, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_130 :
    m7bblo_10abb_evBoxOk 4 ⟨495, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_131 :
    m7bblo_10abb_evBoxOk 4 ⟨497, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_132 :
    m7bblo_10abb_evBoxOk 4 ⟨499, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_133 :
    m7bblo_10abb_evBoxOk 4 ⟨501, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_134 :
    m7bblo_10abb_evBoxOk 4 ⟨503, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_135 :
    m7bblo_10abb_evBoxOk 4 ⟨505, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_136 :
    m7bblo_10abb_evBoxOk 4 ⟨507, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_137 :
    m7bblo_10abb_evBoxOk 4 ⟨509, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_138 :
    m7bblo_10abb_evBoxOk 4 ⟨511, 513, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_139 :
    m7bblo_10abb_evBoxOk 4 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_140 :
    m7bblo_10abb_evBoxOk 4 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_141 :
    m7bblo_10abb_evBoxOk 4 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_142 :
    m7bblo_10abb_evBoxOk 4 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_143 :
    m7bblo_10abb_evBoxOk 4 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_144 :
    m7bblo_10abb_evBoxOk 4 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_145 :
    m7bblo_10abb_evBoxOk 4 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_146 :
    m7bblo_10abb_evBoxOk 4 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_147 :
    m7bblo_10abb_evBoxOk 4 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_148 :
    m7bblo_10abb_evBoxOk 4 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_149 :
    m7bblo_10abb_evBoxOk 4 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_150 :
    m7bblo_10abb_evBoxOk 4 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_151 :
    m7bblo_10abb_evBoxOk 4 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_152 :
    m7bblo_10abb_evBoxOk 4 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_153 :
    m7bblo_10abb_evBoxOk 4 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_154 :
    m7bblo_10abb_evBoxOk 4 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_155 :
    m7bblo_10abb_evBoxOk 4 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_156 :
    m7bblo_10abb_evBoxOk 4 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_157 :
    m7bblo_10abb_evBoxOk 4 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_158 :
    m7bblo_10abb_evBoxOk 4 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_159 :
    m7bblo_10abb_evBoxOk 4 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_160 :
    m7bblo_10abb_evBoxOk 4 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_161 :
    m7bblo_10abb_evBoxOk 4 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_162 :
    m7bblo_10abb_evBoxOk 4 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_163 :
    m7bblo_10abb_evBoxOk 4 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_164 :
    m7bblo_10abb_evBoxOk 4 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_165 :
    m7bblo_10abb_evBoxOk 4 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_166 :
    m7bblo_10abb_evBoxOk 4 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_167 :
    m7bblo_10abb_evBoxOk 4 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_168 :
    m7bblo_10abb_evBoxOk 4 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_169 :
    m7bblo_10abb_evBoxOk 4 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_170 :
    m7bblo_10abb_evBoxOk 4 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_171 :
    m7bblo_10abb_evBoxOk 4 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_172 :
    m7bblo_10abb_evBoxOk 4 ⟨579, 581, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_173 :
    m7bblo_10abb_evBoxOk 4 ⟨581, 583, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_174 :
    m7bblo_10abb_evBoxOk 4 ⟨583, 585, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_175 :
    m7bblo_10abb_evBoxOk 4 ⟨585, 587, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_176 :
    m7bblo_10abb_evBoxOk 4 ⟨587, 589, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_177 :
    m7bblo_10abb_evBoxOk 4 ⟨589, 591, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_178 :
    m7bblo_10abb_evBoxOk 4 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_179 :
    m7bblo_10abb_evBoxOk 4 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_180 :
    m7bblo_10abb_evBoxOk 4 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_181 :
    m7bblo_10abb_evBoxOk 4 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_182 :
    m7bblo_10abb_evBoxOk 4 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_183 :
    m7bblo_10abb_evBoxOk 4 ⟨601, 603, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_184 :
    m7bblo_10abb_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_185 :
    m7bblo_10abb_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_186 :
    m7bblo_10abb_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_187 :
    m7bblo_10abb_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_188 :
    m7bblo_10abb_evBoxOk 4 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_189 :
    m7bblo_10abb_evBoxOk 4 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_190 :
    m7bblo_10abb_evBoxOk 4 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_191 :
    m7bblo_10abb_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_192 :
    m7bblo_10abb_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_193 :
    m7bblo_10abb_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_194 :
    m7bblo_10abb_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_195 :
    m7bblo_10abb_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_196 :
    m7bblo_10abb_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_197 :
    m7bblo_10abb_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_198 :
    m7bblo_10abb_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_199 :
    m7bblo_10abb_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_200 :
    m7bblo_10abb_evBoxOk 4 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_201 :
    m7bblo_10abb_evBoxOk 4 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_202 :
    m7bblo_10abb_evBoxOk 4 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_203 :
    m7bblo_10abb_evBoxOk 4 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_204 :
    m7bblo_10abb_evBoxOk 4 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_205 :
    m7bblo_10abb_evBoxOk 4 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_206 :
    m7bblo_10abb_evBoxOk 4 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_207 :
    m7bblo_10abb_evBoxOk 4 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_208 :
    m7bblo_10abb_evBoxOk 4 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_209 :
    m7bblo_10abb_evBoxOk 4 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_210 :
    m7bblo_10abb_evBoxOk 4 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_211 :
    m7bblo_10abb_evBoxOk 4 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_212 :
    m7bblo_10abb_evBoxOk 4 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_213 :
    m7bblo_10abb_evBoxOk 4 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_214 :
    m7bblo_10abb_evBoxOk 4 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_215 :
    m7bblo_10abb_evBoxOk 4 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_216 :
    m7bblo_10abb_evBoxOk 4 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_217 :
    m7bblo_10abb_evBoxOk 4 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_218 :
    m7bblo_10abb_evBoxOk 4 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_219 :
    m7bblo_10abb_evBoxOk 4 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_220 :
    m7bblo_10abb_evBoxOk 4 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_221 :
    m7bblo_10abb_evBoxOk 4 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_222 :
    m7bblo_10abb_evBoxOk 4 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_223 :
    m7bblo_10abb_evBoxOk 4 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_224 :
    m7bblo_10abb_evBoxOk 4 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_225 :
    m7bblo_10abb_evBoxOk 4 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_226 :
    m7bblo_10abb_evBoxOk 4 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_227 :
    m7bblo_10abb_evBoxOk 4 ⟨323, 324, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_228 :
    m7bblo_10abb_evBoxOk 4 ⟨324, 325, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_229 :
    m7bblo_10abb_evBoxOk 4 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_230 :
    m7bblo_10abb_evBoxOk 4 ⟨326, 327, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_231 :
    m7bblo_10abb_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_232 :
    m7bblo_10abb_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_233 :
    m7bblo_10abb_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_234 :
    m7bblo_10abb_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_235 :
    m7bblo_10abb_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_236 :
    m7bblo_10abb_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_237 :
    m7bblo_10abb_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_238 :
    m7bblo_10abb_evBoxOk 4 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_239 :
    m7bblo_10abb_evBoxOk 4 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_240 :
    m7bblo_10abb_evBoxOk 4 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_241 :
    m7bblo_10abb_evBoxOk 4 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_242 :
    m7bblo_10abb_evBoxOk 4 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_243 :
    m7bblo_10abb_evBoxOk 4 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_244 :
    m7bblo_10abb_evBoxOk 4 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_245 :
    m7bblo_10abb_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_246 :
    m7bblo_10abb_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_247 :
    m7bblo_10abb_evBoxOk 4 ⟨343, 344, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_248 :
    m7bblo_10abb_evBoxOk 4 ⟨172, 173, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_249 :
    m7bblo_10abb_evBoxOk 4 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_250 :
    m7bblo_10abb_evBoxOk 4 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_251 :
    m7bblo_10abb_evBoxOk 4 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_252 :
    m7bblo_10abb_evBoxOk 4 ⟨176, 177, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_253 :
    m7bblo_10abb_evBoxOk 4 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_254 :
    m7bblo_10abb_evBoxOk 4 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_255 :
    m7bblo_10abb_evBoxOk 4 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_256 :
    m7bblo_10abb_evBoxOk 4 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_257 :
    m7bblo_10abb_evBoxOk 4 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_258 :
    m7bblo_10abb_evBoxOk 4 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_259 :
    m7bblo_10abb_evBoxOk 4 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_260 :
    m7bblo_10abb_evBoxOk 4 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_261 :
    m7bblo_10abb_evBoxOk 4 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_262 :
    m7bblo_10abb_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_263 :
    m7bblo_10abb_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_264 :
    m7bblo_10abb_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_265 :
    m7bblo_10abb_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_266 :
    m7bblo_10abb_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_267 :
    m7bblo_10abb_evBoxOk 4 ⟨191, 193, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_268 :
    m7bblo_10abb_evBoxOk 4 ⟨193, 195, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_269 :
    m7bblo_10abb_evBoxOk 4 ⟨195, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_270 :
    m7bblo_10abb_evBoxOk 4 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_271 :
    m7bblo_10abb_evBoxOk 4 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_272 :
    m7bblo_10abb_evBoxOk 4 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_273 :
    m7bblo_10abb_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_274 :
    m7bblo_10abb_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_275 :
    m7bblo_10abb_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_276 :
    m7bblo_10abb_evBoxOk 4 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_277 :
    m7bblo_10abb_evBoxOk 4 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_278 :
    m7bblo_10abb_evBoxOk 4 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_279 :
    m7bblo_10abb_evBoxOk 4 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_280 :
    m7bblo_10abb_evBoxOk 4 ⟨217, 219, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_281 :
    m7bblo_10abb_evBoxOk 4 ⟨219, 221, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_282 :
    m7bblo_10abb_evBoxOk 4 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_283 :
    m7bblo_10abb_evBoxOk 4 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_284 :
    m7bblo_10abb_evBoxOk 4 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_285 :
    m7bblo_10abb_evBoxOk 4 ⟨227, 231, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_286 :
    m7bblo_10abb_evBoxOk 4 ⟨231, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_287 :
    m7bblo_10abb_evBoxOk 4 ⟨235, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_288 :
    m7bblo_10abb_evBoxOk 4 ⟨239, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_289 :
    m7bblo_10abb_evBoxOk 4 ⟨243, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_290 :
    m7bblo_10abb_evBoxOk 4 ⟨247, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_291 :
    m7bblo_10abb_evBoxOk 4 ⟨251, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_292 :
    m7bblo_10abb_evBoxOk 4 ⟨255, 259, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_293 :
    m7bblo_10abb_evBoxOk 4 ⟨259, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_294 :
    m7bblo_10abb_evBoxOk 4 ⟨263, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_295 :
    m7bblo_10abb_evBoxOk 4 ⟨267, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_296 :
    m7bblo_10abb_evBoxOk 4 ⟨271, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_297 :
    m7bblo_10abb_evBoxOk 4 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_298 :
    m7bblo_10abb_evBoxOk 4 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_299 :
    m7bblo_10abb_evBoxOk 4 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_300 :
    m7bblo_10abb_evBoxOk 4 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_301 :
    m7bblo_10abb_evBoxOk 4 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_302 :
    m7bblo_10abb_evBoxOk 4 ⟨295, 303, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_303 :
    m7bblo_10abb_evBoxOk 4 ⟨303, 311, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_304 :
    m7bblo_10abb_evBoxOk 4 ⟨311, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_305 :
    m7bblo_10abb_evBoxOk 4 ⟨319, 327, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_306 :
    m7bblo_10abb_evBoxOk 4 ⟨327, 335, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_307 :
    m7bblo_10abb_evBoxOk 4 ⟨335, 343, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_308 :
    m7bblo_10abb_evBoxOk 4 ⟨343, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_309 :
    m7bblo_10abb_evBoxOk 4 ⟨351, 359, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_310 :
    m7bblo_10abb_evBoxOk 4 ⟨359, 367, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_311 :
    m7bblo_10abb_evBoxOk 4 ⟨367, 375, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_312 :
    m7bblo_10abb_evBoxOk 4 ⟨375, 383, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_313 :
    m7bblo_10abb_evBoxOk 4 ⟨383, 391, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_314 :
    m7bblo_10abb_evBoxOk 4 ⟨391, 399, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_315 :
    m7bblo_10abb_evBoxOk 4 ⟨399, 407, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_316 :
    m7bblo_10abb_evBoxOk 4 ⟨407, 415, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_317 :
    m7bblo_10abb_evBoxOk 4 ⟨415, 423, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_318 :
    m7bblo_10abb_evBoxOk 4 ⟨423, 431, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_319 :
    m7bblo_10abb_evBoxOk 4 ⟨431, 439, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_320 :
    m7bblo_10abb_evBoxOk 4 ⟨439, 455, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_321 :
    m7bblo_10abb_evBoxOk 4 ⟨455, 471, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_322 :
    m7bblo_10abb_evBoxOk 4 ⟨471, 487, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_323 :
    m7bblo_10abb_evBoxOk 4 ⟨487, 503, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_324 :
    m7bblo_10abb_evBoxOk 4 ⟨503, 519, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_325 :
    m7bblo_10abb_evBoxOk 4 ⟨519, 535, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_326 :
    m7bblo_10abb_evBoxOk 4 ⟨535, 551, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_327 :
    m7bblo_10abb_evBoxOk 4 ⟨551, 567, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_328 :
    m7bblo_10abb_evBoxOk 4 ⟨567, 583, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_329 :
    m7bblo_10abb_evBoxOk 4 ⟨583, 599, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_330 :
    m7bblo_10abb_evBoxOk 4 ⟨599, 615, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_331 :
    m7bblo_10abb_evBoxOk 4 ⟨615, 631, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_332 :
    m7bblo_10abb_evBoxOk 4 ⟨631, 647, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_333 :
    m7bblo_10abb_evBoxOk 4 ⟨647, 663, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_334 :
    m7bblo_10abb_evBoxOk 4 ⟨663, 679, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_335 :
    m7bblo_10abb_evBoxOk 4 ⟨679, 695, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_336 :
    m7bblo_10abb_evBoxOk 4 ⟨695, 711, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_337 :
    m7bblo_10abb_evBoxOk 4 ⟨711, 727, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_338 :
    m7bblo_10abb_evBoxOk 4 ⟨727, 759, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_339 :
    m7bblo_10abb_evBoxOk 4 ⟨759, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10abb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      202 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      5 1 (m7bblo_10abb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_59 <|
  hr
private theorem m7bblo_10abb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      484 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      202 32 (m7bblo_10abb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_119 <|
  hr
private theorem m7bblo_10abb_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      595 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      484 64 (m7bblo_10abb_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_179 <|
  hr
private theorem m7bblo_10abb_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      336 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      595 64 (m7bblo_10abb_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_239 <|
  hr
private theorem m7bblo_10abb_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      287 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      336 32 (m7bblo_10abb_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_299 <|
  hr
private theorem m7bblo_10abb_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      287 16 m7bblo_10abb_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10abb_ev4_339 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_10abb_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10abb_m11 m7bblo_10abb_m12 m7bblo_10abb_m22
      m7bblo_10abb_m11Col m7bblo_10abb_m12Col m7bblo_10abb_m22Col
      m7bblo_10abb_hsI m7bblo_10abb_hσI m7bblo_10abb_heI
      4 48 1
      5 1 m7bblo_10abb_ev4_boxes = true :=
  m7bblo_10abb_ev4_ok_s0 <|
  m7bblo_10abb_ev4_ok_s1 <|
  m7bblo_10abb_ev4_ok_s2 <|
  m7bblo_10abb_ev4_ok_s3 <|
  m7bblo_10abb_ev4_ok_s4 <|
  m7bblo_10abb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
