/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 0 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od0_0 :
    m9sbb_00ba_odBoxOk 0
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_1 :
    m9sbb_00ba_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_2 :
    m9sbb_00ba_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_3 :
    m9sbb_00ba_odBoxOk 0
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_4 :
    m9sbb_00ba_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_5 :
    m9sbb_00ba_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_6 :
    m9sbb_00ba_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_7 :
    m9sbb_00ba_odBoxOk 0
      ⟨31, 32, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_8 :
    m9sbb_00ba_odBoxOk 0
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_9 :
    m9sbb_00ba_odBoxOk 0
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_10 :
    m9sbb_00ba_odBoxOk 0
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_11 :
    m9sbb_00ba_odBoxOk 0
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_12 :
    m9sbb_00ba_odBoxOk 0
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_13 :
    m9sbb_00ba_odBoxOk 0
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_14 :
    m9sbb_00ba_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_15 :
    m9sbb_00ba_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_16 :
    m9sbb_00ba_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_17 :
    m9sbb_00ba_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_18 :
    m9sbb_00ba_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_19 :
    m9sbb_00ba_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_20 :
    m9sbb_00ba_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_21 :
    m9sbb_00ba_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_22 :
    m9sbb_00ba_odBoxOk 0
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_23 :
    m9sbb_00ba_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_24 :
    m9sbb_00ba_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_25 :
    m9sbb_00ba_odBoxOk 0
      ⟨49, 50, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_26 :
    m9sbb_00ba_odBoxOk 0
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_27 :
    m9sbb_00ba_odBoxOk 0
      ⟨101, 102, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_28 :
    m9sbb_00ba_odBoxOk 0
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_29 :
    m9sbb_00ba_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_30 :
    m9sbb_00ba_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_31 :
    m9sbb_00ba_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_32 :
    m9sbb_00ba_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_33 :
    m9sbb_00ba_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_34 :
    m9sbb_00ba_odBoxOk 0
      ⟨108, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_35 :
    m9sbb_00ba_odBoxOk 0
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_36 :
    m9sbb_00ba_odBoxOk 0
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_37 :
    m9sbb_00ba_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_38 :
    m9sbb_00ba_odBoxOk 0
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_39 :
    m9sbb_00ba_odBoxOk 0
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_40 :
    m9sbb_00ba_odBoxOk 0
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_41 :
    m9sbb_00ba_odBoxOk 0
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_42 :
    m9sbb_00ba_odBoxOk 0
      ⟨225, 226, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_43 :
    m9sbb_00ba_odBoxOk 0
      ⟨452, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_44 :
    m9sbb_00ba_odBoxOk 0
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_45 :
    m9sbb_00ba_odBoxOk 0
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_46 :
    m9sbb_00ba_odBoxOk 0
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_47 :
    m9sbb_00ba_odBoxOk 0
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_48 :
    m9sbb_00ba_odBoxOk 0
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_49 :
    m9sbb_00ba_odBoxOk 0
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_50 :
    m9sbb_00ba_odBoxOk 0
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_51 :
    m9sbb_00ba_odBoxOk 0
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_52 :
    m9sbb_00ba_odBoxOk 0
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_53 :
    m9sbb_00ba_odBoxOk 0
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_54 :
    m9sbb_00ba_odBoxOk 0
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_55 :
    m9sbb_00ba_odBoxOk 0
      ⟨464, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_56 :
    m9sbb_00ba_odBoxOk 0
      ⟨465, 467, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_57 :
    m9sbb_00ba_odBoxOk 0
      ⟨467, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_58 :
    m9sbb_00ba_odBoxOk 0
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_59 :
    m9sbb_00ba_odBoxOk 0
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_60 :
    m9sbb_00ba_odBoxOk 0
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_61 :
    m9sbb_00ba_odBoxOk 0
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_62 :
    m9sbb_00ba_odBoxOk 0
      ⟨477, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_63 :
    m9sbb_00ba_odBoxOk 0
      ⟨479, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_64 :
    m9sbb_00ba_odBoxOk 0
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_65 :
    m9sbb_00ba_odBoxOk 0
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_66 :
    m9sbb_00ba_odBoxOk 0
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_67 :
    m9sbb_00ba_odBoxOk 0
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_68 :
    m9sbb_00ba_odBoxOk 0
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_69 :
    m9sbb_00ba_odBoxOk 0
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_70 :
    m9sbb_00ba_odBoxOk 0
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_71 :
    m9sbb_00ba_odBoxOk 0
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_72 :
    m9sbb_00ba_odBoxOk 0
      ⟨515, 519, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_73 :
    m9sbb_00ba_odBoxOk 0
      ⟨519, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_74 :
    m9sbb_00ba_odBoxOk 0
      ⟨527, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_75 :
    m9sbb_00ba_odBoxOk 0
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_76 :
    m9sbb_00ba_odBoxOk 0
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_77 :
    m9sbb_00ba_odBoxOk 0
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_78 :
    m9sbb_00ba_odBoxOk 0
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_79 :
    m9sbb_00ba_odBoxOk 0
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_80 :
    m9sbb_00ba_odBoxOk 0
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_81 :
    m9sbb_00ba_odBoxOk 0
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_82 :
    m9sbb_00ba_odBoxOk 0
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_83 :
    m9sbb_00ba_odBoxOk 0
      ⟨599, 607, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_84 :
    m9sbb_00ba_odBoxOk 0
      ⟨607, 615, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_85 :
    m9sbb_00ba_odBoxOk 0
      ⟨615, 623, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_86 :
    m9sbb_00ba_odBoxOk 0
      ⟨623, 631, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_87 :
    m9sbb_00ba_odBoxOk 0
      ⟨631, 647, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_88 :
    m9sbb_00ba_odBoxOk 0
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_89 :
    m9sbb_00ba_odBoxOk 0
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_90 :
    m9sbb_00ba_odBoxOk 0
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_91 :
    m9sbb_00ba_odBoxOk 0
      ⟨695, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_92 :
    m9sbb_00ba_odBoxOk 0
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_93 :
    m9sbb_00ba_odBoxOk 0
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_94 :
    m9sbb_00ba_odBoxOk 0
      ⟨743, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_95 :
    m9sbb_00ba_odBoxOk 0
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_96 :
    m9sbb_00ba_odBoxOk 0
      ⟨775, 791, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_97 :
    m9sbb_00ba_odBoxOk 0
      ⟨791, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_98 :
    m9sbb_00ba_odBoxOk 0
      ⟨807, 823, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_99 :
    m9sbb_00ba_odBoxOk 0
      ⟨823, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_100 :
    m9sbb_00ba_odBoxOk 0
      ⟨839, 855, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_101 :
    m9sbb_00ba_odBoxOk 0
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_102 :
    m9sbb_00ba_odBoxOk 0
      ⟨871, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_103 :
    m9sbb_00ba_odBoxOk 0
      ⟨887, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_104 :
    m9sbb_00ba_odBoxOk 0
      ⟨903, 919, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_105 :
    m9sbb_00ba_odBoxOk 0
      ⟨919, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_106 :
    m9sbb_00ba_odBoxOk 0
      ⟨935, 951, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_107 :
    m9sbb_00ba_odBoxOk 0
      ⟨951, 983, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_108 :
    m9sbb_00ba_odBoxOk 0
      ⟨983, 1015, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_109 :
    m9sbb_00ba_odBoxOk 0
      ⟨1015, 1047, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_110 :
    m9sbb_00ba_odBoxOk 0
      ⟨1047, 1079, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_111 :
    m9sbb_00ba_odBoxOk 0
      ⟨1079, 1111, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_112 :
    m9sbb_00ba_odBoxOk 0
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_113 :
    m9sbb_00ba_odBoxOk 0
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_114 :
    m9sbb_00ba_odBoxOk 0
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_115 :
    m9sbb_00ba_odBoxOk 0
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_116 :
    m9sbb_00ba_odBoxOk 0
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_117 :
    m9sbb_00ba_odBoxOk 0
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_118 :
    m9sbb_00ba_odBoxOk 0
      ⟨1303, 1335, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_119 :
    m9sbb_00ba_odBoxOk 0
      ⟨1335, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_120 :
    m9sbb_00ba_odBoxOk 0
      ⟨1367, 1399, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_121 :
    m9sbb_00ba_odBoxOk 0
      ⟨1399, 1431, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_122 :
    m9sbb_00ba_odBoxOk 0
      ⟨1431, 1463, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_123 :
    m9sbb_00ba_odBoxOk 0
      ⟨1463, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_124 :
    m9sbb_00ba_odBoxOk 0
      ⟨1495, 1527, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_125 :
    m9sbb_00ba_odBoxOk 0
      ⟨1527, 1559, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_126 :
    m9sbb_00ba_odBoxOk 0
      ⟨1559, 1591, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_127 :
    m9sbb_00ba_odBoxOk 0
      ⟨1591, 1655, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_128 :
    m9sbb_00ba_odBoxOk 0
      ⟨1655, 1719, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_129 :
    m9sbb_00ba_odBoxOk 0
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_130 :
    m9sbb_00ba_odBoxOk 0
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_131 :
    m9sbb_00ba_odBoxOk 0
      ⟨1847, 1911, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_132 :
    m9sbb_00ba_odBoxOk 0
      ⟨1911, 1975, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_133 :
    m9sbb_00ba_odBoxOk 0
      ⟨1975, 2039, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_134 :
    m9sbb_00ba_odBoxOk 0
      ⟨2039, 2103, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_135 :
    m9sbb_00ba_odBoxOk 0
      ⟨2103, 2167, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_136 :
    m9sbb_00ba_odBoxOk 0
      ⟨2167, 2231, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_137 :
    m9sbb_00ba_odBoxOk 0
      ⟨2231, 2295, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_138 :
    m9sbb_00ba_odBoxOk 0
      ⟨2295, 2359, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_139 :
    m9sbb_00ba_odBoxOk 0
      ⟨2359, 2423, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_140 :
    m9sbb_00ba_odBoxOk 0
      ⟨2423, 2487, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_141 :
    m9sbb_00ba_odBoxOk 0
      ⟨2487, 2551, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_142 :
    m9sbb_00ba_odBoxOk 0
      ⟨2551, 2615, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_143 :
    m9sbb_00ba_odBoxOk 0
      ⟨2615, 2679, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_144 :
    m9sbb_00ba_odBoxOk 0
      ⟨2679, 2743, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_145 :
    m9sbb_00ba_odBoxOk 0
      ⟨2743, 2871, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_146 :
    m9sbb_00ba_odBoxOk 0
      ⟨5742, 5943, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_147 :
    m9sbb_00ba_odBoxOk 0
      ⟨5943, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      473 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      3 1 (m9sbb_00ba_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_59 <|
  hr
private theorem m9sbb_00ba_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      1367 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      473 64 (m9sbb_00ba_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_119 <|
  hr
private theorem m9sbb_00ba_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      1367 64 m9sbb_00ba_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od0_147 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00ba_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 0
      48 1
      3 1 m9sbb_00ba_od0_boxes = true :=
  m9sbb_00ba_od0_ok_s0 <|
  m9sbb_00ba_od0_ok_s1 <|
  m9sbb_00ba_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
