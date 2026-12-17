/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.5184]x[1.3625,1.36375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_08bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_08bba_od6_0 :
    b4_08bba_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_1 :
    b4_08bba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_2 :
    b4_08bba_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_3 :
    b4_08bba_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_4 :
    b4_08bba_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_5 :
    b4_08bba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_6 :
    b4_08bba_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_7 :
    b4_08bba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_8 :
    b4_08bba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_9 :
    b4_08bba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_10 :
    b4_08bba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_11 :
    b4_08bba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_12 :
    b4_08bba_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_13 :
    b4_08bba_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_14 :
    b4_08bba_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_15 :
    b4_08bba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_16 :
    b4_08bba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_17 :
    b4_08bba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_18 :
    b4_08bba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_19 :
    b4_08bba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_20 :
    b4_08bba_odBoxOk 6
      ⟨487, 488, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_21 :
    b4_08bba_odBoxOk 6
      ⟨488, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_22 :
    b4_08bba_odBoxOk 6
      ⟨489, 490, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_23 :
    b4_08bba_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_24 :
    b4_08bba_odBoxOk 6
      ⟨491, 493, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_25 :
    b4_08bba_odBoxOk 6
      ⟨493, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_26 :
    b4_08bba_odBoxOk 6
      ⟨495, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_27 :
    b4_08bba_odBoxOk 6
      ⟨497, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_28 :
    b4_08bba_odBoxOk 6
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_29 :
    b4_08bba_odBoxOk 6
      ⟨501, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_30 :
    b4_08bba_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_31 :
    b4_08bba_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_32 :
    b4_08bba_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_33 :
    b4_08bba_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_34 :
    b4_08bba_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_35 :
    b4_08bba_odBoxOk 6
      ⟨513, 517, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_36 :
    b4_08bba_odBoxOk 6
      ⟨517, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_37 :
    b4_08bba_odBoxOk 6
      ⟨521, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_38 :
    b4_08bba_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_39 :
    b4_08bba_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_40 :
    b4_08bba_odBoxOk 6
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_41 :
    b4_08bba_odBoxOk 6
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_42 :
    b4_08bba_odBoxOk 6
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_43 :
    b4_08bba_odBoxOk 6
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_44 :
    b4_08bba_odBoxOk 6
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_45 :
    b4_08bba_odBoxOk 6
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_46 :
    b4_08bba_odBoxOk 6
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_47 :
    b4_08bba_odBoxOk 6
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_48 :
    b4_08bba_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_49 :
    b4_08bba_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_50 :
    b4_08bba_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_51 :
    b4_08bba_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_52 :
    b4_08bba_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_53 :
    b4_08bba_odBoxOk 6
      ⟨585, 593, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_54 :
    b4_08bba_odBoxOk 6
      ⟨593, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_55 :
    b4_08bba_odBoxOk 6
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_56 :
    b4_08bba_odBoxOk 6
      ⟨609, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_57 :
    b4_08bba_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_58 :
    b4_08bba_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_59 :
    b4_08bba_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_60 :
    b4_08bba_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_61 :
    b4_08bba_odBoxOk 6
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_62 :
    b4_08bba_odBoxOk 6
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_63 :
    b4_08bba_odBoxOk 6
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_64 :
    b4_08bba_odBoxOk 6
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_65 :
    b4_08bba_odBoxOk 6
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_66 :
    b4_08bba_odBoxOk 6
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_67 :
    b4_08bba_odBoxOk 6
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_68 :
    b4_08bba_odBoxOk 6
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_69 :
    b4_08bba_odBoxOk 6
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_70 :
    b4_08bba_odBoxOk 6
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_71 :
    b4_08bba_odBoxOk 6
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_72 :
    b4_08bba_odBoxOk 6
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_73 :
    b4_08bba_odBoxOk 6
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_74 :
    b4_08bba_odBoxOk 6
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_75 :
    b4_08bba_odBoxOk 6
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_76 :
    b4_08bba_odBoxOk 6
      ⟨769, 777, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_77 :
    b4_08bba_odBoxOk 6
      ⟨777, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_78 :
    b4_08bba_odBoxOk 6
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_79 :
    b4_08bba_odBoxOk 6
      ⟨793, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_80 :
    b4_08bba_odBoxOk 6
      ⟨801, 809, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_81 :
    b4_08bba_odBoxOk 6
      ⟨809, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_82 :
    b4_08bba_odBoxOk 6
      ⟨817, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_83 :
    b4_08bba_odBoxOk 6
      ⟨825, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_84 :
    b4_08bba_odBoxOk 6
      ⟨833, 841, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_85 :
    b4_08bba_odBoxOk 6
      ⟨841, 849, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_86 :
    b4_08bba_odBoxOk 6
      ⟨849, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_87 :
    b4_08bba_odBoxOk 6
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_88 :
    b4_08bba_odBoxOk 6
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_89 :
    b4_08bba_odBoxOk 6
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_90 :
    b4_08bba_odBoxOk 6
      ⟨881, 897, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_91 :
    b4_08bba_odBoxOk 6
      ⟨897, 913, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_92 :
    b4_08bba_odBoxOk 6
      ⟨913, 929, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_93 :
    b4_08bba_odBoxOk 6
      ⟨929, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_94 :
    b4_08bba_odBoxOk 6
      ⟨945, 961, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_95 :
    b4_08bba_odBoxOk 6
      ⟨961, 977, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_96 :
    b4_08bba_odBoxOk 6
      ⟨977, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_97 :
    b4_08bba_odBoxOk 6
      ⟨993, 1009, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_98 :
    b4_08bba_odBoxOk 6
      ⟨1009, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_99 :
    b4_08bba_odBoxOk 6
      ⟨1025, 1041, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_100 :
    b4_08bba_odBoxOk 6
      ⟨1041, 1057, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_101 :
    b4_08bba_odBoxOk 6
      ⟨1057, 1073, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_102 :
    b4_08bba_odBoxOk 6
      ⟨1073, 1089, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_103 :
    b4_08bba_odBoxOk 6
      ⟨1089, 1105, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_104 :
    b4_08bba_odBoxOk 6
      ⟨1105, 1121, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_105 :
    b4_08bba_odBoxOk 6
      ⟨1121, 1137, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_106 :
    b4_08bba_odBoxOk 6
      ⟨1137, 1153, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_107 :
    b4_08bba_odBoxOk 6
      ⟨1153, 1185, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_108 :
    b4_08bba_odBoxOk 6
      ⟨1185, 1217, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_109 :
    b4_08bba_odBoxOk 6
      ⟨1217, 1249, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_110 :
    b4_08bba_odBoxOk 6
      ⟨1249, 1281, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_111 :
    b4_08bba_odBoxOk 6
      ⟨1281, 1313, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_112 :
    b4_08bba_odBoxOk 6
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_113 :
    b4_08bba_odBoxOk 6
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_114 :
    b4_08bba_odBoxOk 6
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_115 :
    b4_08bba_odBoxOk 6
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_116 :
    b4_08bba_odBoxOk 6
      ⟨1441, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_117 :
    b4_08bba_odBoxOk 6
      ⟨1473, 1505, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_118 :
    b4_08bba_odBoxOk 6
      ⟨1505, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_119 :
    b4_08bba_odBoxOk 6
      ⟨1537, 1569, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_120 :
    b4_08bba_odBoxOk 6
      ⟨1569, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_121 :
    b4_08bba_odBoxOk 6
      ⟨1601, 1665, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_122 :
    b4_08bba_odBoxOk 6
      ⟨1665, 1729, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_123 :
    b4_08bba_odBoxOk 6
      ⟨1729, 1793, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_124 :
    b4_08bba_odBoxOk 6
      ⟨1793, 1857, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_125 :
    b4_08bba_odBoxOk 6
      ⟨1857, 1921, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_126 :
    b4_08bba_odBoxOk 6
      ⟨1921, 1985, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_127 :
    b4_08bba_odBoxOk 6
      ⟨1985, 2049, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_128 :
    b4_08bba_odBoxOk 6
      ⟨2049, 2113, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_129 :
    b4_08bba_odBoxOk 6
      ⟨2113, 2177, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_130 :
    b4_08bba_odBoxOk 6
      ⟨2177, 2241, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_131 :
    b4_08bba_odBoxOk 6
      ⟨2241, 2305, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_132 :
    b4_08bba_odBoxOk 6
      ⟨2305, 2369, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_133 :
    b4_08bba_odBoxOk 6
      ⟨2369, 2433, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_134 :
    b4_08bba_odBoxOk 6
      ⟨2433, 2497, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_135 :
    b4_08bba_odBoxOk 6
      ⟨2497, 2625, 64, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_136 :
    b4_08bba_odBoxOk 6
      ⟨2625, 2753, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_137 :
    b4_08bba_odBoxOk 6
      ⟨2753, 2881, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_138 :
    b4_08bba_odBoxOk 6
      ⟨5762, 5953, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_139 :
    b4_08bba_odBoxOk 6
      ⟨5953, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_08bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      641 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      7 1 (b4_08bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_59 <|
  hr
private theorem b4_08bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      1569 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      641 64 (b4_08bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_119 <|
  hr
private theorem b4_08bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      1569 64 b4_08bba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_08bba_od6_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_08bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08bba_pPos b4_08bba_pNeg b4_08bba_pPosCol b4_08bba_pNegCol
      10354 10368 27250 27275 20000 6
      48 1
      7 1 b4_08bba_od6_boxes = true :=
  b4_08bba_od6_ok_s0 <|
  b4_08bba_od6_ok_s1 <|
  b4_08bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
