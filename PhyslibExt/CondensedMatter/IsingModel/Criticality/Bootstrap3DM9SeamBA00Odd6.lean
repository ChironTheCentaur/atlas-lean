/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBA00Core

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.370937,1.371719]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9sba_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sba_00_od6_0 :
    m9sba_00_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_1 :
    m9sba_00_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_2 :
    m9sba_00_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_3 :
    m9sba_00_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_4 :
    m9sba_00_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_5 :
    m9sba_00_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_6 :
    m9sba_00_odBoxOk 6
      ⟨118, 119, 16, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_7 :
    m9sba_00_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_8 :
    m9sba_00_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_9 :
    m9sba_00_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_10 :
    m9sba_00_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_11 :
    m9sba_00_odBoxOk 6
      ⟨242, 243, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_12 :
    m9sba_00_odBoxOk 6
      ⟨486, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_13 :
    m9sba_00_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_14 :
    m9sba_00_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_15 :
    m9sba_00_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_16 :
    m9sba_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_17 :
    m9sba_00_odBoxOk 6
      ⟨491, 492, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_18 :
    m9sba_00_odBoxOk 6
      ⟨492, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_19 :
    m9sba_00_odBoxOk 6
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_20 :
    m9sba_00_odBoxOk 6
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_21 :
    m9sba_00_odBoxOk 6
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_22 :
    m9sba_00_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_23 :
    m9sba_00_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_24 :
    m9sba_00_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_25 :
    m9sba_00_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_26 :
    m9sba_00_odBoxOk 6
      ⟨500, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_27 :
    m9sba_00_odBoxOk 6
      ⟨501, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_28 :
    m9sba_00_odBoxOk 6
      ⟨503, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_29 :
    m9sba_00_odBoxOk 6
      ⟨505, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_30 :
    m9sba_00_odBoxOk 6
      ⟨507, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_31 :
    m9sba_00_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_32 :
    m9sba_00_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_33 :
    m9sba_00_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_34 :
    m9sba_00_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_35 :
    m9sba_00_odBoxOk 6
      ⟨517, 521, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_36 :
    m9sba_00_odBoxOk 6
      ⟨521, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_37 :
    m9sba_00_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_38 :
    m9sba_00_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_39 :
    m9sba_00_odBoxOk 6
      ⟨533, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_40 :
    m9sba_00_odBoxOk 6
      ⟨537, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_41 :
    m9sba_00_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_42 :
    m9sba_00_odBoxOk 6
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_43 :
    m9sba_00_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_44 :
    m9sba_00_odBoxOk 6
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_45 :
    m9sba_00_odBoxOk 6
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_46 :
    m9sba_00_odBoxOk 6
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_47 :
    m9sba_00_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_48 :
    m9sba_00_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_49 :
    m9sba_00_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_50 :
    m9sba_00_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_51 :
    m9sba_00_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_52 :
    m9sba_00_odBoxOk 6
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_53 :
    m9sba_00_odBoxOk 6
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_54 :
    m9sba_00_odBoxOk 6
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_55 :
    m9sba_00_odBoxOk 6
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_56 :
    m9sba_00_odBoxOk 6
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_57 :
    m9sba_00_odBoxOk 6
      ⟨605, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_58 :
    m9sba_00_odBoxOk 6
      ⟨609, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_59 :
    m9sba_00_odBoxOk 6
      ⟨613, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_60 :
    m9sba_00_odBoxOk 6
      ⟨617, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_61 :
    m9sba_00_odBoxOk 6
      ⟨621, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_62 :
    m9sba_00_odBoxOk 6
      ⟨625, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_63 :
    m9sba_00_odBoxOk 6
      ⟨629, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_64 :
    m9sba_00_odBoxOk 6
      ⟨633, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_65 :
    m9sba_00_odBoxOk 6
      ⟨637, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_66 :
    m9sba_00_odBoxOk 6
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_67 :
    m9sba_00_odBoxOk 6
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_68 :
    m9sba_00_odBoxOk 6
      ⟨649, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_69 :
    m9sba_00_odBoxOk 6
      ⟨653, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_70 :
    m9sba_00_odBoxOk 6
      ⟨657, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_71 :
    m9sba_00_odBoxOk 6
      ⟨661, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_72 :
    m9sba_00_odBoxOk 6
      ⟨665, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_73 :
    m9sba_00_odBoxOk 6
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_74 :
    m9sba_00_odBoxOk 6
      ⟨673, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_75 :
    m9sba_00_odBoxOk 6
      ⟨677, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_76 :
    m9sba_00_odBoxOk 6
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_77 :
    m9sba_00_odBoxOk 6
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_78 :
    m9sba_00_odBoxOk 6
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_79 :
    m9sba_00_odBoxOk 6
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_80 :
    m9sba_00_odBoxOk 6
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_81 :
    m9sba_00_odBoxOk 6
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_82 :
    m9sba_00_odBoxOk 6
      ⟨705, 709, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_83 :
    m9sba_00_odBoxOk 6
      ⟨709, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_84 :
    m9sba_00_odBoxOk 6
      ⟨713, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_85 :
    m9sba_00_odBoxOk 6
      ⟨717, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_86 :
    m9sba_00_odBoxOk 6
      ⟨721, 725, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_87 :
    m9sba_00_odBoxOk 6
      ⟨725, 729, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_88 :
    m9sba_00_odBoxOk 6
      ⟨729, 733, 64, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_89 :
    m9sba_00_odBoxOk 6
      ⟨733, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_90 :
    m9sba_00_odBoxOk 6
      ⟨735, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_91 :
    m9sba_00_odBoxOk 6
      ⟨737, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_92 :
    m9sba_00_odBoxOk 6
      ⟨739, 743, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_93 :
    m9sba_00_odBoxOk 6
      ⟨743, 747, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_94 :
    m9sba_00_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_95 :
    m9sba_00_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_96 :
    m9sba_00_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_97 :
    m9sba_00_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_98 :
    m9sba_00_odBoxOk 6
      ⟨763, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_99 :
    m9sba_00_odBoxOk 6
      ⟨767, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_100 :
    m9sba_00_odBoxOk 6
      ⟨771, 775, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_101 :
    m9sba_00_odBoxOk 6
      ⟨775, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_102 :
    m9sba_00_odBoxOk 6
      ⟨779, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_103 :
    m9sba_00_odBoxOk 6
      ⟨783, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_104 :
    m9sba_00_odBoxOk 6
      ⟨787, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_105 :
    m9sba_00_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_106 :
    m9sba_00_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_107 :
    m9sba_00_odBoxOk 6
      ⟨799, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_108 :
    m9sba_00_odBoxOk 6
      ⟨803, 811, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_109 :
    m9sba_00_odBoxOk 6
      ⟨811, 819, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_110 :
    m9sba_00_odBoxOk 6
      ⟨819, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_111 :
    m9sba_00_odBoxOk 6
      ⟨827, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_112 :
    m9sba_00_odBoxOk 6
      ⟨835, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_113 :
    m9sba_00_odBoxOk 6
      ⟨843, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_114 :
    m9sba_00_odBoxOk 6
      ⟨851, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_115 :
    m9sba_00_odBoxOk 6
      ⟨859, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_116 :
    m9sba_00_odBoxOk 6
      ⟨867, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_117 :
    m9sba_00_odBoxOk 6
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_118 :
    m9sba_00_odBoxOk 6
      ⟨883, 891, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_119 :
    m9sba_00_odBoxOk 6
      ⟨891, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_120 :
    m9sba_00_odBoxOk 6
      ⟨899, 907, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_121 :
    m9sba_00_odBoxOk 6
      ⟨907, 915, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_122 :
    m9sba_00_odBoxOk 6
      ⟨915, 931, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_123 :
    m9sba_00_odBoxOk 6
      ⟨931, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_124 :
    m9sba_00_odBoxOk 6
      ⟨947, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_125 :
    m9sba_00_odBoxOk 6
      ⟨963, 979, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_126 :
    m9sba_00_odBoxOk 6
      ⟨979, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_127 :
    m9sba_00_odBoxOk 6
      ⟨995, 1011, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_128 :
    m9sba_00_odBoxOk 6
      ⟨1011, 1027, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_129 :
    m9sba_00_odBoxOk 6
      ⟨1027, 1043, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_130 :
    m9sba_00_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_131 :
    m9sba_00_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_132 :
    m9sba_00_odBoxOk 6
      ⟨1075, 1091, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_133 :
    m9sba_00_odBoxOk 6
      ⟨1091, 1107, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_134 :
    m9sba_00_odBoxOk 6
      ⟨1107, 1123, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_135 :
    m9sba_00_odBoxOk 6
      ⟨1123, 1139, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_136 :
    m9sba_00_odBoxOk 6
      ⟨1139, 1155, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_137 :
    m9sba_00_odBoxOk 6
      ⟨1155, 1187, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_138 :
    m9sba_00_odBoxOk 6
      ⟨1187, 1219, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_139 :
    m9sba_00_odBoxOk 6
      ⟨1219, 1251, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_140 :
    m9sba_00_odBoxOk 6
      ⟨1251, 1283, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_141 :
    m9sba_00_odBoxOk 6
      ⟨1283, 1315, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_142 :
    m9sba_00_odBoxOk 6
      ⟨1315, 1347, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_143 :
    m9sba_00_odBoxOk 6
      ⟨1347, 1379, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_144 :
    m9sba_00_odBoxOk 6
      ⟨1379, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_145 :
    m9sba_00_odBoxOk 6
      ⟨1411, 1443, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_146 :
    m9sba_00_odBoxOk 6
      ⟨1443, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_147 :
    m9sba_00_odBoxOk 6
      ⟨1475, 1507, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_148 :
    m9sba_00_odBoxOk 6
      ⟨1507, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_149 :
    m9sba_00_odBoxOk 6
      ⟨1539, 1571, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_150 :
    m9sba_00_odBoxOk 6
      ⟨1571, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_151 :
    m9sba_00_odBoxOk 6
      ⟨1603, 1635, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_152 :
    m9sba_00_odBoxOk 6
      ⟨1635, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_153 :
    m9sba_00_odBoxOk 6
      ⟨1667, 1699, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_154 :
    m9sba_00_odBoxOk 6
      ⟨1699, 1763, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_155 :
    m9sba_00_odBoxOk 6
      ⟨1763, 1827, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_156 :
    m9sba_00_odBoxOk 6
      ⟨1827, 1891, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_157 :
    m9sba_00_odBoxOk 6
      ⟨1891, 1955, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_158 :
    m9sba_00_odBoxOk 6
      ⟨1955, 2019, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_159 :
    m9sba_00_odBoxOk 6
      ⟨2019, 2083, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_160 :
    m9sba_00_odBoxOk 6
      ⟨2083, 2147, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_161 :
    m9sba_00_odBoxOk 6
      ⟨2147, 2211, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_162 :
    m9sba_00_odBoxOk 6
      ⟨2211, 2275, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_163 :
    m9sba_00_odBoxOk 6
      ⟨2275, 2339, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_164 :
    m9sba_00_odBoxOk 6
      ⟨2339, 2403, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_165 :
    m9sba_00_odBoxOk 6
      ⟨2403, 2467, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_166 :
    m9sba_00_odBoxOk 6
      ⟨2467, 2531, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_167 :
    m9sba_00_odBoxOk 6
      ⟨2531, 2595, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_168 :
    m9sba_00_odBoxOk 6
      ⟨2595, 2659, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_169 :
    m9sba_00_odBoxOk 6
      ⟨2659, 2723, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_170 :
    m9sba_00_odBoxOk 6
      ⟨2723, 2787, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_171 :
    m9sba_00_odBoxOk 6
      ⟨2787, 2915, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_172 :
    m9sba_00_odBoxOk 6
      ⟨5830, 5987, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_173 :
    m9sba_00_odBoxOk 6
      ⟨5987, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sba_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      617 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      7 1 (m9sba_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_59 <|
  hr
private theorem m9sba_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      899 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      617 64 (m9sba_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_119 <|
  hr
private theorem m9sba_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      899 64 m9sba_00_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sba_00_od6_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sba_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_pPos m9sba_00_pNeg m9sba_00_pPosCol m9sba_00_pNegCol
      16480 16512 43870 43895 32000 6
      48 1
      7 1 m9sba_00_od6_boxes = true :=
  m9sba_00_od6_ok_s0 <|
  m9sba_00_od6_ok_s1 <|
  m9sba_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
