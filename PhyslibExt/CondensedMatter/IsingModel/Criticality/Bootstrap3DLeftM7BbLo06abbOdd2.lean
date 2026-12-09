/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06abbCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.335938,1.336875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bblo_06abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06abb_od2_0 :
    m7bblo_06abb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_1 :
    m7bblo_06abb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_2 :
    m7bblo_06abb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_3 :
    m7bblo_06abb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_4 :
    m7bblo_06abb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_5 :
    m7bblo_06abb_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_6 :
    m7bblo_06abb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_7 :
    m7bblo_06abb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_8 :
    m7bblo_06abb_odBoxOk 2
      ⟨112, 113, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_9 :
    m7bblo_06abb_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_10 :
    m7bblo_06abb_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_11 :
    m7bblo_06abb_odBoxOk 2
      ⟨115, 116, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_12 :
    m7bblo_06abb_odBoxOk 2
      ⟨116, 117, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_13 :
    m7bblo_06abb_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_14 :
    m7bblo_06abb_odBoxOk 2
      ⟨118, 119, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_15 :
    m7bblo_06abb_odBoxOk 2
      ⟨119, 120, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_16 :
    m7bblo_06abb_odBoxOk 2
      ⟨120, 121, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_17 :
    m7bblo_06abb_odBoxOk 2
      ⟨121, 122, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_18 :
    m7bblo_06abb_odBoxOk 2
      ⟨122, 123, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_19 :
    m7bblo_06abb_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_20 :
    m7bblo_06abb_odBoxOk 2
      ⟨124, 125, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_21 :
    m7bblo_06abb_odBoxOk 2
      ⟨125, 126, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_22 :
    m7bblo_06abb_odBoxOk 2
      ⟨126, 127, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_23 :
    m7bblo_06abb_odBoxOk 2
      ⟨127, 128, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_24 :
    m7bblo_06abb_odBoxOk 2
      ⟨128, 129, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_25 :
    m7bblo_06abb_odBoxOk 2
      ⟨129, 130, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_26 :
    m7bblo_06abb_odBoxOk 2
      ⟨260, 261, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_27 :
    m7bblo_06abb_odBoxOk 2
      ⟨261, 262, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_28 :
    m7bblo_06abb_odBoxOk 2
      ⟨262, 263, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_29 :
    m7bblo_06abb_odBoxOk 2
      ⟨263, 264, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_30 :
    m7bblo_06abb_odBoxOk 2
      ⟨264, 265, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_31 :
    m7bblo_06abb_odBoxOk 2
      ⟨265, 266, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_32 :
    m7bblo_06abb_odBoxOk 2
      ⟨266, 267, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_33 :
    m7bblo_06abb_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_34 :
    m7bblo_06abb_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_35 :
    m7bblo_06abb_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_36 :
    m7bblo_06abb_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_37 :
    m7bblo_06abb_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_38 :
    m7bblo_06abb_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_39 :
    m7bblo_06abb_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_40 :
    m7bblo_06abb_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_41 :
    m7bblo_06abb_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_42 :
    m7bblo_06abb_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_43 :
    m7bblo_06abb_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_44 :
    m7bblo_06abb_odBoxOk 2
      ⟨278, 279, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_45 :
    m7bblo_06abb_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_46 :
    m7bblo_06abb_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_47 :
    m7bblo_06abb_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_48 :
    m7bblo_06abb_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_49 :
    m7bblo_06abb_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_50 :
    m7bblo_06abb_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_51 :
    m7bblo_06abb_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_52 :
    m7bblo_06abb_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_53 :
    m7bblo_06abb_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_54 :
    m7bblo_06abb_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_55 :
    m7bblo_06abb_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_56 :
    m7bblo_06abb_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_57 :
    m7bblo_06abb_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_58 :
    m7bblo_06abb_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_59 :
    m7bblo_06abb_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_60 :
    m7bblo_06abb_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_61 :
    m7bblo_06abb_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_62 :
    m7bblo_06abb_odBoxOk 2
      ⟨575, 576, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_63 :
    m7bblo_06abb_odBoxOk 2
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_64 :
    m7bblo_06abb_odBoxOk 2
      ⟨577, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_65 :
    m7bblo_06abb_odBoxOk 2
      ⟨579, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_66 :
    m7bblo_06abb_odBoxOk 2
      ⟨581, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_67 :
    m7bblo_06abb_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_68 :
    m7bblo_06abb_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_69 :
    m7bblo_06abb_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_70 :
    m7bblo_06abb_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_71 :
    m7bblo_06abb_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_72 :
    m7bblo_06abb_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_73 :
    m7bblo_06abb_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_74 :
    m7bblo_06abb_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_75 :
    m7bblo_06abb_odBoxOk 2
      ⟨599, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_76 :
    m7bblo_06abb_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_77 :
    m7bblo_06abb_odBoxOk 2
      ⟨607, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_78 :
    m7bblo_06abb_odBoxOk 2
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_79 :
    m7bblo_06abb_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_80 :
    m7bblo_06abb_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_81 :
    m7bblo_06abb_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_82 :
    m7bblo_06abb_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_83 :
    m7bblo_06abb_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_84 :
    m7bblo_06abb_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_85 :
    m7bblo_06abb_odBoxOk 2
      ⟨639, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_86 :
    m7bblo_06abb_odBoxOk 2
      ⟨643, 647, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_87 :
    m7bblo_06abb_odBoxOk 2
      ⟨647, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_88 :
    m7bblo_06abb_odBoxOk 2
      ⟨651, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_89 :
    m7bblo_06abb_odBoxOk 2
      ⟨655, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_90 :
    m7bblo_06abb_odBoxOk 2
      ⟨663, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_91 :
    m7bblo_06abb_odBoxOk 2
      ⟨671, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_92 :
    m7bblo_06abb_odBoxOk 2
      ⟨679, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_93 :
    m7bblo_06abb_odBoxOk 2
      ⟨687, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_94 :
    m7bblo_06abb_odBoxOk 2
      ⟨695, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_95 :
    m7bblo_06abb_odBoxOk 2
      ⟨703, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_96 :
    m7bblo_06abb_odBoxOk 2
      ⟨711, 719, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_97 :
    m7bblo_06abb_odBoxOk 2
      ⟨719, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_98 :
    m7bblo_06abb_odBoxOk 2
      ⟨727, 735, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_99 :
    m7bblo_06abb_odBoxOk 2
      ⟨735, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_100 :
    m7bblo_06abb_odBoxOk 2
      ⟨743, 751, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_101 :
    m7bblo_06abb_odBoxOk 2
      ⟨751, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_102 :
    m7bblo_06abb_odBoxOk 2
      ⟨759, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_103 :
    m7bblo_06abb_odBoxOk 2
      ⟨767, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_104 :
    m7bblo_06abb_odBoxOk 2
      ⟨775, 783, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_105 :
    m7bblo_06abb_odBoxOk 2
      ⟨783, 791, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_106 :
    m7bblo_06abb_odBoxOk 2
      ⟨791, 799, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_107 :
    m7bblo_06abb_odBoxOk 2
      ⟨799, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_108 :
    m7bblo_06abb_odBoxOk 2
      ⟨807, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_109 :
    m7bblo_06abb_odBoxOk 2
      ⟨815, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_110 :
    m7bblo_06abb_odBoxOk 2
      ⟨823, 831, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_111 :
    m7bblo_06abb_odBoxOk 2
      ⟨831, 839, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_112 :
    m7bblo_06abb_odBoxOk 2
      ⟨839, 847, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_113 :
    m7bblo_06abb_odBoxOk 2
      ⟨847, 855, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_114 :
    m7bblo_06abb_odBoxOk 2
      ⟨855, 863, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_115 :
    m7bblo_06abb_odBoxOk 2
      ⟨863, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_116 :
    m7bblo_06abb_odBoxOk 2
      ⟨871, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_117 :
    m7bblo_06abb_odBoxOk 2
      ⟨887, 903, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_118 :
    m7bblo_06abb_odBoxOk 2
      ⟨903, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_119 :
    m7bblo_06abb_odBoxOk 2
      ⟨919, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_120 :
    m7bblo_06abb_odBoxOk 2
      ⟨935, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_121 :
    m7bblo_06abb_odBoxOk 2
      ⟨951, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_122 :
    m7bblo_06abb_odBoxOk 2
      ⟨967, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_123 :
    m7bblo_06abb_odBoxOk 2
      ⟨983, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_124 :
    m7bblo_06abb_odBoxOk 2
      ⟨999, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_125 :
    m7bblo_06abb_odBoxOk 2
      ⟨1015, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_126 :
    m7bblo_06abb_odBoxOk 2
      ⟨1031, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_127 :
    m7bblo_06abb_odBoxOk 2
      ⟨1047, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_128 :
    m7bblo_06abb_odBoxOk 2
      ⟨1063, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_129 :
    m7bblo_06abb_odBoxOk 2
      ⟨1079, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_130 :
    m7bblo_06abb_odBoxOk 2
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_131 :
    m7bblo_06abb_odBoxOk 2
      ⟨1111, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_132 :
    m7bblo_06abb_odBoxOk 2
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_133 :
    m7bblo_06abb_odBoxOk 2
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_134 :
    m7bblo_06abb_odBoxOk 2
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_135 :
    m7bblo_06abb_odBoxOk 2
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_136 :
    m7bblo_06abb_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_137 :
    m7bblo_06abb_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_138 :
    m7bblo_06abb_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_139 :
    m7bblo_06abb_odBoxOk 2
      ⟨1239, 1255, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_140 :
    m7bblo_06abb_odBoxOk 2
      ⟨1255, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_141 :
    m7bblo_06abb_odBoxOk 2
      ⟨1271, 1287, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_142 :
    m7bblo_06abb_odBoxOk 2
      ⟨1287, 1303, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_143 :
    m7bblo_06abb_odBoxOk 2
      ⟨1303, 1335, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_144 :
    m7bblo_06abb_odBoxOk 2
      ⟨1335, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_145 :
    m7bblo_06abb_odBoxOk 2
      ⟨1367, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_146 :
    m7bblo_06abb_odBoxOk 2
      ⟨1399, 1431, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_147 :
    m7bblo_06abb_odBoxOk 2
      ⟨1431, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_148 :
    m7bblo_06abb_odBoxOk 2
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_149 :
    m7bblo_06abb_odBoxOk 2
      ⟨1495, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_150 :
    m7bblo_06abb_odBoxOk 2
      ⟨1527, 1559, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_151 :
    m7bblo_06abb_odBoxOk 2
      ⟨1559, 1591, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_152 :
    m7bblo_06abb_odBoxOk 2
      ⟨1591, 1623, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_153 :
    m7bblo_06abb_odBoxOk 2
      ⟨1623, 1655, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_154 :
    m7bblo_06abb_odBoxOk 2
      ⟨1655, 1687, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_155 :
    m7bblo_06abb_odBoxOk 2
      ⟨1687, 1719, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_156 :
    m7bblo_06abb_odBoxOk 2
      ⟨1719, 1751, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_157 :
    m7bblo_06abb_odBoxOk 2
      ⟨1751, 1815, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_158 :
    m7bblo_06abb_odBoxOk 2
      ⟨1815, 1879, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_159 :
    m7bblo_06abb_odBoxOk 2
      ⟨1879, 1943, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_160 :
    m7bblo_06abb_odBoxOk 2
      ⟨1943, 2007, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_161 :
    m7bblo_06abb_odBoxOk 2
      ⟨2007, 2071, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_162 :
    m7bblo_06abb_odBoxOk 2
      ⟨2071, 2135, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_163 :
    m7bblo_06abb_odBoxOk 2
      ⟨2135, 2199, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_164 :
    m7bblo_06abb_odBoxOk 2
      ⟨2199, 2263, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_165 :
    m7bblo_06abb_odBoxOk 2
      ⟨2263, 2327, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_166 :
    m7bblo_06abb_odBoxOk 2
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_167 :
    m7bblo_06abb_odBoxOk 2
      ⟨2391, 2455, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_168 :
    m7bblo_06abb_odBoxOk 2
      ⟨2455, 2519, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_169 :
    m7bblo_06abb_odBoxOk 2
      ⟨2519, 2647, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_170 :
    m7bblo_06abb_odBoxOk 2
      ⟨2647, 2775, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_171 :
    m7bblo_06abb_odBoxOk 2
      ⟨2775, 2903, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_172 :
    m7bblo_06abb_odBoxOk 2
      ⟨2903, 3031, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_173 :
    m7bblo_06abb_odBoxOk 2
      ⟨3031, 3159, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_174 :
    m7bblo_06abb_odBoxOk 2
      ⟨3159, 3287, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_175 :
    m7bblo_06abb_odBoxOk 2
      ⟨3287, 3415, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_176 :
    m7bblo_06abb_odBoxOk 2
      ⟨3415, 3543, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_177 :
    m7bblo_06abb_odBoxOk 2
      ⟨3543, 3671, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_178 :
    m7bblo_06abb_odBoxOk 2
      ⟨3671, 3799, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_179 :
    m7bblo_06abb_odBoxOk 2
      ⟨3799, 3927, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_180 :
    m7bblo_06abb_odBoxOk 2
      ⟨3927, 4055, 128, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_181 :
    m7bblo_06abb_odBoxOk 2
      ⟨4055, 4311, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_182 :
    m7bblo_06abb_odBoxOk 2
      ⟨4311, 4567, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_183 :
    m7bblo_06abb_odBoxOk 2
      ⟨4567, 4823, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_184 :
    m7bblo_06abb_odBoxOk 2
      ⟨4823, 5079, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_185 :
    m7bblo_06abb_odBoxOk 2
      ⟨5079, 5335, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_186 :
    m7bblo_06abb_odBoxOk 2
      ⟨5335, 5591, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_187 :
    m7bblo_06abb_odBoxOk 2
      ⟨5591, 5847, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_188 :
    m7bblo_06abb_odBoxOk 2
      ⟨5847, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06abb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      573 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      3 1 (m7bblo_06abb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_59 <|
  hr
private theorem m7bblo_06abb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      935 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      573 128 (m7bblo_06abb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_119 <|
  hr
private theorem m7bblo_06abb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      3927 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      935 128 (m7bblo_06abb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_179 <|
  hr
private theorem m7bblo_06abb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      3927 128 m7bblo_06abb_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06abb_od2_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06abb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06abb_pPos m7bblo_06abb_pNeg m7bblo_06abb_pPosCol m7bblo_06abb_pNegCol
      8228 8240 21375 21390 16000 2
      48 1
      3 1 m7bblo_06abb_od2_boxes = true :=
  m7bblo_06abb_od2_ok_s0 <|
  m7bblo_06abb_od2_ok_s1 <|
  m7bblo_06abb_od2_ok_s2 <|
  m7bblo_06abb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
