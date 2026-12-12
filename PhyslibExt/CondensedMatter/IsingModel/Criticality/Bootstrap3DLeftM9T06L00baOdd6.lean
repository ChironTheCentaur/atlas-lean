/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00baCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.516875]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t06l_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00ba_od6_0 :
    m9t06l_00ba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_1 :
    m9t06l_00ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_2 :
    m9t06l_00ba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_3 :
    m9t06l_00ba_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_4 :
    m9t06l_00ba_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_5 :
    m9t06l_00ba_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_6 :
    m9t06l_00ba_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_7 :
    m9t06l_00ba_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_8 :
    m9t06l_00ba_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_9 :
    m9t06l_00ba_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_10 :
    m9t06l_00ba_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_11 :
    m9t06l_00ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_12 :
    m9t06l_00ba_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_13 :
    m9t06l_00ba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_14 :
    m9t06l_00ba_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_15 :
    m9t06l_00ba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_16 :
    m9t06l_00ba_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_17 :
    m9t06l_00ba_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_18 :
    m9t06l_00ba_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_19 :
    m9t06l_00ba_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_20 :
    m9t06l_00ba_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_21 :
    m9t06l_00ba_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_22 :
    m9t06l_00ba_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_23 :
    m9t06l_00ba_odBoxOk 6
      ⟨1017, 1018, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_24 :
    m9t06l_00ba_odBoxOk 6
      ⟨509, 510, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_25 :
    m9t06l_00ba_odBoxOk 6
      ⟨510, 511, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_26 :
    m9t06l_00ba_odBoxOk 6
      ⟨511, 512, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_27 :
    m9t06l_00ba_odBoxOk 6
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_28 :
    m9t06l_00ba_odBoxOk 6
      ⟨513, 515, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_29 :
    m9t06l_00ba_odBoxOk 6
      ⟨515, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_30 :
    m9t06l_00ba_odBoxOk 6
      ⟨517, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_31 :
    m9t06l_00ba_odBoxOk 6
      ⟨519, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_32 :
    m9t06l_00ba_odBoxOk 6
      ⟨521, 525, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_33 :
    m9t06l_00ba_odBoxOk 6
      ⟨525, 529, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_34 :
    m9t06l_00ba_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_35 :
    m9t06l_00ba_odBoxOk 6
      ⟨533, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_36 :
    m9t06l_00ba_odBoxOk 6
      ⟨537, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_37 :
    m9t06l_00ba_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_38 :
    m9t06l_00ba_odBoxOk 6
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_39 :
    m9t06l_00ba_odBoxOk 6
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_40 :
    m9t06l_00ba_odBoxOk 6
      ⟨553, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_41 :
    m9t06l_00ba_odBoxOk 6
      ⟨561, 569, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_42 :
    m9t06l_00ba_odBoxOk 6
      ⟨569, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_43 :
    m9t06l_00ba_odBoxOk 6
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_44 :
    m9t06l_00ba_odBoxOk 6
      ⟨585, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_45 :
    m9t06l_00ba_odBoxOk 6
      ⟨593, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_46 :
    m9t06l_00ba_odBoxOk 6
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_47 :
    m9t06l_00ba_odBoxOk 6
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_48 :
    m9t06l_00ba_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_49 :
    m9t06l_00ba_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_50 :
    m9t06l_00ba_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_51 :
    m9t06l_00ba_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_52 :
    m9t06l_00ba_odBoxOk 6
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_53 :
    m9t06l_00ba_odBoxOk 6
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_54 :
    m9t06l_00ba_odBoxOk 6
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_55 :
    m9t06l_00ba_odBoxOk 6
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_56 :
    m9t06l_00ba_odBoxOk 6
      ⟨681, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_57 :
    m9t06l_00ba_odBoxOk 6
      ⟨689, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_58 :
    m9t06l_00ba_odBoxOk 6
      ⟨697, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_59 :
    m9t06l_00ba_odBoxOk 6
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_60 :
    m9t06l_00ba_odBoxOk 6
      ⟨713, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_61 :
    m9t06l_00ba_odBoxOk 6
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_62 :
    m9t06l_00ba_odBoxOk 6
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_63 :
    m9t06l_00ba_odBoxOk 6
      ⟨729, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_64 :
    m9t06l_00ba_odBoxOk 6
      ⟨733, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_65 :
    m9t06l_00ba_odBoxOk 6
      ⟨737, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_66 :
    m9t06l_00ba_odBoxOk 6
      ⟨741, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_67 :
    m9t06l_00ba_odBoxOk 6
      ⟨745, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_68 :
    m9t06l_00ba_odBoxOk 6
      ⟨749, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_69 :
    m9t06l_00ba_odBoxOk 6
      ⟨753, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_70 :
    m9t06l_00ba_odBoxOk 6
      ⟨757, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_71 :
    m9t06l_00ba_odBoxOk 6
      ⟨761, 765, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_72 :
    m9t06l_00ba_odBoxOk 6
      ⟨765, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_73 :
    m9t06l_00ba_odBoxOk 6
      ⟨767, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_74 :
    m9t06l_00ba_odBoxOk 6
      ⟨769, 771, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_75 :
    m9t06l_00ba_odBoxOk 6
      ⟨771, 773, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_76 :
    m9t06l_00ba_odBoxOk 6
      ⟨773, 775, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_77 :
    m9t06l_00ba_odBoxOk 6
      ⟨775, 777, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_78 :
    m9t06l_00ba_odBoxOk 6
      ⟨777, 779, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_79 :
    m9t06l_00ba_odBoxOk 6
      ⟨779, 781, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_80 :
    m9t06l_00ba_odBoxOk 6
      ⟨781, 783, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_81 :
    m9t06l_00ba_odBoxOk 6
      ⟨783, 785, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_82 :
    m9t06l_00ba_odBoxOk 6
      ⟨785, 787, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_83 :
    m9t06l_00ba_odBoxOk 6
      ⟨787, 789, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_84 :
    m9t06l_00ba_odBoxOk 6
      ⟨789, 791, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_85 :
    m9t06l_00ba_odBoxOk 6
      ⟨791, 793, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_86 :
    m9t06l_00ba_odBoxOk 6
      ⟨793, 795, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_87 :
    m9t06l_00ba_odBoxOk 6
      ⟨795, 799, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_88 :
    m9t06l_00ba_odBoxOk 6
      ⟨799, 803, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_89 :
    m9t06l_00ba_odBoxOk 6
      ⟨803, 807, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_90 :
    m9t06l_00ba_odBoxOk 6
      ⟨807, 811, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_91 :
    m9t06l_00ba_odBoxOk 6
      ⟨811, 815, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_92 :
    m9t06l_00ba_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_93 :
    m9t06l_00ba_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_94 :
    m9t06l_00ba_odBoxOk 6
      ⟨823, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_95 :
    m9t06l_00ba_odBoxOk 6
      ⟨827, 835, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_96 :
    m9t06l_00ba_odBoxOk 6
      ⟨835, 843, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_97 :
    m9t06l_00ba_odBoxOk 6
      ⟨843, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_98 :
    m9t06l_00ba_odBoxOk 6
      ⟨851, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_99 :
    m9t06l_00ba_odBoxOk 6
      ⟨859, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_100 :
    m9t06l_00ba_odBoxOk 6
      ⟨867, 875, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_101 :
    m9t06l_00ba_odBoxOk 6
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_102 :
    m9t06l_00ba_odBoxOk 6
      ⟨883, 891, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_103 :
    m9t06l_00ba_odBoxOk 6
      ⟨891, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_104 :
    m9t06l_00ba_odBoxOk 6
      ⟨899, 915, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_105 :
    m9t06l_00ba_odBoxOk 6
      ⟨915, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_106 :
    m9t06l_00ba_odBoxOk 6
      ⟨931, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_107 :
    m9t06l_00ba_odBoxOk 6
      ⟨947, 963, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_108 :
    m9t06l_00ba_odBoxOk 6
      ⟨963, 979, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_109 :
    m9t06l_00ba_odBoxOk 6
      ⟨979, 995, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_110 :
    m9t06l_00ba_odBoxOk 6
      ⟨995, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_111 :
    m9t06l_00ba_odBoxOk 6
      ⟨1011, 1027, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_112 :
    m9t06l_00ba_odBoxOk 6
      ⟨1027, 1043, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_113 :
    m9t06l_00ba_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_114 :
    m9t06l_00ba_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_115 :
    m9t06l_00ba_odBoxOk 6
      ⟨1075, 1107, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_116 :
    m9t06l_00ba_odBoxOk 6
      ⟨1107, 1139, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_117 :
    m9t06l_00ba_odBoxOk 6
      ⟨1139, 1171, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_118 :
    m9t06l_00ba_odBoxOk 6
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_119 :
    m9t06l_00ba_odBoxOk 6
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_120 :
    m9t06l_00ba_odBoxOk 6
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_121 :
    m9t06l_00ba_odBoxOk 6
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_122 :
    m9t06l_00ba_odBoxOk 6
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_123 :
    m9t06l_00ba_odBoxOk 6
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_124 :
    m9t06l_00ba_odBoxOk 6
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_125 :
    m9t06l_00ba_odBoxOk 6
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_126 :
    m9t06l_00ba_odBoxOk 6
      ⟨1427, 1459, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_127 :
    m9t06l_00ba_odBoxOk 6
      ⟨1459, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_128 :
    m9t06l_00ba_odBoxOk 6
      ⟨1491, 1523, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_129 :
    m9t06l_00ba_odBoxOk 6
      ⟨1523, 1587, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_130 :
    m9t06l_00ba_odBoxOk 6
      ⟨1587, 1651, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_131 :
    m9t06l_00ba_odBoxOk 6
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_132 :
    m9t06l_00ba_odBoxOk 6
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_133 :
    m9t06l_00ba_odBoxOk 6
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_134 :
    m9t06l_00ba_odBoxOk 6
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_135 :
    m9t06l_00ba_odBoxOk 6
      ⟨1907, 1971, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_136 :
    m9t06l_00ba_odBoxOk 6
      ⟨1971, 2035, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_137 :
    m9t06l_00ba_odBoxOk 6
      ⟨2035, 2099, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_138 :
    m9t06l_00ba_odBoxOk 6
      ⟨2099, 2163, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_139 :
    m9t06l_00ba_odBoxOk 6
      ⟨2163, 2227, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_140 :
    m9t06l_00ba_odBoxOk 6
      ⟨2227, 2291, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_141 :
    m9t06l_00ba_odBoxOk 6
      ⟨2291, 2355, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_142 :
    m9t06l_00ba_odBoxOk 6
      ⟨2355, 2419, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_143 :
    m9t06l_00ba_odBoxOk 6
      ⟨2419, 2483, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_144 :
    m9t06l_00ba_odBoxOk 6
      ⟨2483, 2547, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_145 :
    m9t06l_00ba_odBoxOk 6
      ⟨2547, 2675, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_146 :
    m9t06l_00ba_odBoxOk 6
      ⟨2675, 2803, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_147 :
    m9t06l_00ba_odBoxOk 6
      ⟨2803, 2931, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_148 :
    m9t06l_00ba_odBoxOk 6
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      713 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      7 1 (m9t06l_00ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_59 <|
  hr
private theorem m9t06l_00ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      1235 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      713 64 (m9t06l_00ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_119 <|
  hr
private theorem m9t06l_00ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      1235 64 m9t06l_00ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od6_148 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06l_00ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 6
      48 1
      7 1 m9t06l_00ba_od6_boxes = true :=
  m9t06l_00ba_od6_ok_s0 <|
  m9t06l_00ba_od6_ok_s1 <|
  m9t06l_00ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
