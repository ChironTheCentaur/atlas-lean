/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.2875,1.28875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_35bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35bba_od2_0 :
    m7a_35bba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_1 :
    m7a_35bba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_2 :
    m7a_35bba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_3 :
    m7a_35bba_odBoxOk 2
      ⟨51, 52, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_4 :
    m7a_35bba_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_5 :
    m7a_35bba_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_6 :
    m7a_35bba_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_7 :
    m7a_35bba_odBoxOk 2
      ⟨107, 108, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_8 :
    m7a_35bba_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_9 :
    m7a_35bba_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_10 :
    m7a_35bba_odBoxOk 2
      ⟨218, 219, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_11 :
    m7a_35bba_odBoxOk 2
      ⟨219, 220, 64, 45, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_12 :
    m7a_35bba_odBoxOk 2
      ⟨440, 441, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_13 :
    m7a_35bba_odBoxOk 2
      ⟨441, 442, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_14 :
    m7a_35bba_odBoxOk 2
      ⟨442, 443, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_15 :
    m7a_35bba_odBoxOk 2
      ⟨443, 444, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_16 :
    m7a_35bba_odBoxOk 2
      ⟨444, 445, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_17 :
    m7a_35bba_odBoxOk 2
      ⟨445, 446, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_18 :
    m7a_35bba_odBoxOk 2
      ⟨223, 224, 64, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_19 :
    m7a_35bba_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_20 :
    m7a_35bba_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_21 :
    m7a_35bba_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_22 :
    m7a_35bba_odBoxOk 2
      ⟨451, 452, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_23 :
    m7a_35bba_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_24 :
    m7a_35bba_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_25 :
    m7a_35bba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_26 :
    m7a_35bba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_27 :
    m7a_35bba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_28 :
    m7a_35bba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_29 :
    m7a_35bba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_30 :
    m7a_35bba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_31 :
    m7a_35bba_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_32 :
    m7a_35bba_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_33 :
    m7a_35bba_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_34 :
    m7a_35bba_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_35 :
    m7a_35bba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_36 :
    m7a_35bba_odBoxOk 2
      ⟨122, 123, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_37 :
    m7a_35bba_odBoxOk 2
      ⟨123, 124, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_38 :
    m7a_35bba_odBoxOk 2
      ⟨124, 125, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_39 :
    m7a_35bba_odBoxOk 2
      ⟨125, 126, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_40 :
    m7a_35bba_odBoxOk 2
      ⟨126, 127, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_41 :
    m7a_35bba_odBoxOk 2
      ⟨127, 128, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_42 :
    m7a_35bba_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_43 :
    m7a_35bba_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_44 :
    m7a_35bba_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_45 :
    m7a_35bba_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_46 :
    m7a_35bba_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_47 :
    m7a_35bba_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_48 :
    m7a_35bba_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_49 :
    m7a_35bba_odBoxOk 2
      ⟨135, 136, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_50 :
    m7a_35bba_odBoxOk 2
      ⟨136, 137, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_51 :
    m7a_35bba_odBoxOk 2
      ⟨137, 138, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_52 :
    m7a_35bba_odBoxOk 2
      ⟨138, 139, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_53 :
    m7a_35bba_odBoxOk 2
      ⟨139, 140, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_54 :
    m7a_35bba_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_55 :
    m7a_35bba_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_56 :
    m7a_35bba_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_57 :
    m7a_35bba_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_58 :
    m7a_35bba_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_59 :
    m7a_35bba_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_60 :
    m7a_35bba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_61 :
    m7a_35bba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_62 :
    m7a_35bba_odBoxOk 2
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_63 :
    m7a_35bba_odBoxOk 2
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_64 :
    m7a_35bba_odBoxOk 2
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_65 :
    m7a_35bba_odBoxOk 2
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_66 :
    m7a_35bba_odBoxOk 2
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_67 :
    m7a_35bba_odBoxOk 2
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_68 :
    m7a_35bba_odBoxOk 2
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_69 :
    m7a_35bba_odBoxOk 2
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_70 :
    m7a_35bba_odBoxOk 2
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_71 :
    m7a_35bba_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_72 :
    m7a_35bba_odBoxOk 2
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_73 :
    m7a_35bba_odBoxOk 2
      ⟨593, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_74 :
    m7a_35bba_odBoxOk 2
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_75 :
    m7a_35bba_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_76 :
    m7a_35bba_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_77 :
    m7a_35bba_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_78 :
    m7a_35bba_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_79 :
    m7a_35bba_odBoxOk 2
      ⟨605, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_80 :
    m7a_35bba_odBoxOk 2
      ⟨609, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_81 :
    m7a_35bba_odBoxOk 2
      ⟨613, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_82 :
    m7a_35bba_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_83 :
    m7a_35bba_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_84 :
    m7a_35bba_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_85 :
    m7a_35bba_odBoxOk 2
      ⟨629, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_86 :
    m7a_35bba_odBoxOk 2
      ⟨637, 645, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_87 :
    m7a_35bba_odBoxOk 2
      ⟨645, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_88 :
    m7a_35bba_odBoxOk 2
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_89 :
    m7a_35bba_odBoxOk 2
      ⟨661, 669, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_90 :
    m7a_35bba_odBoxOk 2
      ⟨669, 677, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_91 :
    m7a_35bba_odBoxOk 2
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_92 :
    m7a_35bba_odBoxOk 2
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_93 :
    m7a_35bba_odBoxOk 2
      ⟨693, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_94 :
    m7a_35bba_odBoxOk 2
      ⟨709, 725, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_95 :
    m7a_35bba_odBoxOk 2
      ⟨725, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_96 :
    m7a_35bba_odBoxOk 2
      ⟨741, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_97 :
    m7a_35bba_odBoxOk 2
      ⟨757, 773, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_98 :
    m7a_35bba_odBoxOk 2
      ⟨773, 789, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_99 :
    m7a_35bba_odBoxOk 2
      ⟨789, 805, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_100 :
    m7a_35bba_odBoxOk 2
      ⟨805, 821, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_101 :
    m7a_35bba_odBoxOk 2
      ⟨821, 837, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_102 :
    m7a_35bba_odBoxOk 2
      ⟨837, 869, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_103 :
    m7a_35bba_odBoxOk 2
      ⟨869, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_104 :
    m7a_35bba_odBoxOk 2
      ⟨901, 933, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_105 :
    m7a_35bba_odBoxOk 2
      ⟨933, 965, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_106 :
    m7a_35bba_odBoxOk 2
      ⟨965, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_107 :
    m7a_35bba_odBoxOk 2
      ⟨997, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_108 :
    m7a_35bba_odBoxOk 2
      ⟨1029, 1061, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_109 :
    m7a_35bba_odBoxOk 2
      ⟨1061, 1093, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_110 :
    m7a_35bba_odBoxOk 2
      ⟨1093, 1125, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_111 :
    m7a_35bba_odBoxOk 2
      ⟨1125, 1157, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_112 :
    m7a_35bba_odBoxOk 2
      ⟨1157, 1189, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_113 :
    m7a_35bba_odBoxOk 2
      ⟨1189, 1221, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_114 :
    m7a_35bba_odBoxOk 2
      ⟨1221, 1253, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_115 :
    m7a_35bba_odBoxOk 2
      ⟨1253, 1285, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_116 :
    m7a_35bba_odBoxOk 2
      ⟨1285, 1349, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_117 :
    m7a_35bba_odBoxOk 2
      ⟨1349, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_118 :
    m7a_35bba_odBoxOk 2
      ⟨1413, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_119 :
    m7a_35bba_odBoxOk 2
      ⟨1477, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_120 :
    m7a_35bba_odBoxOk 2
      ⟨1541, 1605, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_121 :
    m7a_35bba_odBoxOk 2
      ⟨1605, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_122 :
    m7a_35bba_odBoxOk 2
      ⟨1669, 1733, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_123 :
    m7a_35bba_odBoxOk 2
      ⟨1733, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_124 :
    m7a_35bba_odBoxOk 2
      ⟨1797, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_125 :
    m7a_35bba_odBoxOk 2
      ⟨1861, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_126 :
    m7a_35bba_odBoxOk 2
      ⟨1925, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_127 :
    m7a_35bba_odBoxOk 2
      ⟨1989, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_128 :
    m7a_35bba_odBoxOk 2
      ⟨2053, 2117, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_129 :
    m7a_35bba_odBoxOk 2
      ⟨2117, 2245, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_130 :
    m7a_35bba_odBoxOk 2
      ⟨2245, 2373, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_131 :
    m7a_35bba_odBoxOk 2
      ⟨2373, 2501, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_132 :
    m7a_35bba_odBoxOk 2
      ⟨2501, 2629, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_133 :
    m7a_35bba_odBoxOk 2
      ⟨2629, 2757, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_134 :
    m7a_35bba_odBoxOk 2
      ⟨2757, 2885, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_135 :
    m7a_35bba_odBoxOk 2
      ⟨2885, 3013, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_136 :
    m7a_35bba_odBoxOk 2
      ⟨3013, 3141, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_137 :
    m7a_35bba_odBoxOk 2
      ⟨3141, 3269, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_138 :
    m7a_35bba_odBoxOk 2
      ⟨3269, 3397, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_139 :
    m7a_35bba_odBoxOk 2
      ⟨3397, 3525, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_140 :
    m7a_35bba_odBoxOk 2
      ⟨3525, 3781, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_141 :
    m7a_35bba_odBoxOk 2
      ⟨3781, 4037, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_142 :
    m7a_35bba_odBoxOk 2
      ⟨4037, 4293, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_143 :
    m7a_35bba_odBoxOk 2
      ⟨4293, 4549, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_144 :
    m7a_35bba_odBoxOk 2
      ⟨4549, 4805, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_145 :
    m7a_35bba_odBoxOk 2
      ⟨4805, 5061, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_146 :
    m7a_35bba_odBoxOk 2
      ⟨5061, 5317, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_147 :
    m7a_35bba_odBoxOk 2
      ⟨5317, 5573, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_148 :
    m7a_35bba_odBoxOk 2
      ⟨5573, 5829, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_149 :
    m7a_35bba_odBoxOk 2
      ⟨5829, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      288 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      3 1 (m7a_35bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_59 <|
  hr
private theorem m7a_35bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      1541 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      288 64 (m7a_35bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_119 <|
  hr
private theorem m7a_35bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      1541 128 m7a_35bba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bba_od2_149 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bba_pPos m7a_35bba_pNeg m7a_35bba_pPosCol m7a_35bba_pNegCol
      2057 2060 5150 5155 4000 2
      48 1
      3 1 m7a_35bba_od2_boxes = true :=
  m7a_35bba_od2_ok_s0 <|
  m7a_35bba_od2_ok_s1 <|
  m7a_35bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
