/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0205bCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.3865,1.387]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t02_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_05b_od6_0 :
    m9t02_05b_odBoxOk 6
      ⟨56, 57, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_1 :
    m9t02_05b_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_2 :
    m9t02_05b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_3 :
    m9t02_05b_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_4 :
    m9t02_05b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_5 :
    m9t02_05b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_6 :
    m9t02_05b_odBoxOk 6
      ⟨120, 121, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_7 :
    m9t02_05b_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_8 :
    m9t02_05b_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_9 :
    m9t02_05b_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_10 :
    m9t02_05b_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_11 :
    m9t02_05b_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_12 :
    m9t02_05b_odBoxOk 6
      ⟨247, 248, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_13 :
    m9t02_05b_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_14 :
    m9t02_05b_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_15 :
    m9t02_05b_odBoxOk 6
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_16 :
    m9t02_05b_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_17 :
    m9t02_05b_odBoxOk 6
      ⟨500, 501, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_18 :
    m9t02_05b_odBoxOk 6
      ⟨1002, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_19 :
    m9t02_05b_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_20 :
    m9t02_05b_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_21 :
    m9t02_05b_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_22 :
    m9t02_05b_odBoxOk 6
      ⟨503, 504, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_23 :
    m9t02_05b_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_24 :
    m9t02_05b_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_25 :
    m9t02_05b_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_26 :
    m9t02_05b_odBoxOk 6
      ⟨507, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_27 :
    m9t02_05b_odBoxOk 6
      ⟨509, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_28 :
    m9t02_05b_odBoxOk 6
      ⟨511, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_29 :
    m9t02_05b_odBoxOk 6
      ⟨513, 515, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_30 :
    m9t02_05b_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_31 :
    m9t02_05b_odBoxOk 6
      ⟨517, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_32 :
    m9t02_05b_odBoxOk 6
      ⟨521, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_33 :
    m9t02_05b_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_34 :
    m9t02_05b_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_35 :
    m9t02_05b_odBoxOk 6
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_36 :
    m9t02_05b_odBoxOk 6
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_37 :
    m9t02_05b_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_38 :
    m9t02_05b_odBoxOk 6
      ⟨545, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_39 :
    m9t02_05b_odBoxOk 6
      ⟨553, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_40 :
    m9t02_05b_odBoxOk 6
      ⟨561, 569, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_41 :
    m9t02_05b_odBoxOk 6
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_42 :
    m9t02_05b_odBoxOk 6
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_43 :
    m9t02_05b_odBoxOk 6
      ⟨585, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_44 :
    m9t02_05b_odBoxOk 6
      ⟨593, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_45 :
    m9t02_05b_odBoxOk 6
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_46 :
    m9t02_05b_odBoxOk 6
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_47 :
    m9t02_05b_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_48 :
    m9t02_05b_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_49 :
    m9t02_05b_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_50 :
    m9t02_05b_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_51 :
    m9t02_05b_odBoxOk 6
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_52 :
    m9t02_05b_odBoxOk 6
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_53 :
    m9t02_05b_odBoxOk 6
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_54 :
    m9t02_05b_odBoxOk 6
      ⟨673, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_55 :
    m9t02_05b_odBoxOk 6
      ⟨681, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_56 :
    m9t02_05b_odBoxOk 6
      ⟨689, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_57 :
    m9t02_05b_odBoxOk 6
      ⟨697, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_58 :
    m9t02_05b_odBoxOk 6
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_59 :
    m9t02_05b_odBoxOk 6
      ⟨713, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_60 :
    m9t02_05b_odBoxOk 6
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_61 :
    m9t02_05b_odBoxOk 6
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_62 :
    m9t02_05b_odBoxOk 6
      ⟨729, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_63 :
    m9t02_05b_odBoxOk 6
      ⟨733, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_64 :
    m9t02_05b_odBoxOk 6
      ⟨737, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_65 :
    m9t02_05b_odBoxOk 6
      ⟨741, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_66 :
    m9t02_05b_odBoxOk 6
      ⟨745, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_67 :
    m9t02_05b_odBoxOk 6
      ⟨749, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_68 :
    m9t02_05b_odBoxOk 6
      ⟨753, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_69 :
    m9t02_05b_odBoxOk 6
      ⟨757, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_70 :
    m9t02_05b_odBoxOk 6
      ⟨761, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_71 :
    m9t02_05b_odBoxOk 6
      ⟨765, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_72 :
    m9t02_05b_odBoxOk 6
      ⟨769, 773, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_73 :
    m9t02_05b_odBoxOk 6
      ⟨773, 777, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_74 :
    m9t02_05b_odBoxOk 6
      ⟨777, 781, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_75 :
    m9t02_05b_odBoxOk 6
      ⟨781, 785, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_76 :
    m9t02_05b_odBoxOk 6
      ⟨785, 789, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_77 :
    m9t02_05b_odBoxOk 6
      ⟨789, 793, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_78 :
    m9t02_05b_odBoxOk 6
      ⟨793, 797, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_79 :
    m9t02_05b_odBoxOk 6
      ⟨797, 801, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_80 :
    m9t02_05b_odBoxOk 6
      ⟨801, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_81 :
    m9t02_05b_odBoxOk 6
      ⟨805, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_82 :
    m9t02_05b_odBoxOk 6
      ⟨809, 817, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_83 :
    m9t02_05b_odBoxOk 6
      ⟨817, 825, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_84 :
    m9t02_05b_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_85 :
    m9t02_05b_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_86 :
    m9t02_05b_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_87 :
    m9t02_05b_odBoxOk 6
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_88 :
    m9t02_05b_odBoxOk 6
      ⟨857, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_89 :
    m9t02_05b_odBoxOk 6
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_90 :
    m9t02_05b_odBoxOk 6
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_91 :
    m9t02_05b_odBoxOk 6
      ⟨881, 897, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_92 :
    m9t02_05b_odBoxOk 6
      ⟨897, 913, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_93 :
    m9t02_05b_odBoxOk 6
      ⟨913, 929, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_94 :
    m9t02_05b_odBoxOk 6
      ⟨929, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_95 :
    m9t02_05b_odBoxOk 6
      ⟨945, 961, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_96 :
    m9t02_05b_odBoxOk 6
      ⟨961, 977, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_97 :
    m9t02_05b_odBoxOk 6
      ⟨977, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_98 :
    m9t02_05b_odBoxOk 6
      ⟨993, 1009, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_99 :
    m9t02_05b_odBoxOk 6
      ⟨1009, 1025, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_100 :
    m9t02_05b_odBoxOk 6
      ⟨1025, 1041, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_101 :
    m9t02_05b_odBoxOk 6
      ⟨1041, 1073, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_102 :
    m9t02_05b_odBoxOk 6
      ⟨1073, 1105, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_103 :
    m9t02_05b_odBoxOk 6
      ⟨1105, 1137, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_104 :
    m9t02_05b_odBoxOk 6
      ⟨1137, 1169, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_105 :
    m9t02_05b_odBoxOk 6
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_106 :
    m9t02_05b_odBoxOk 6
      ⟨1201, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_107 :
    m9t02_05b_odBoxOk 6
      ⟨1233, 1265, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_108 :
    m9t02_05b_odBoxOk 6
      ⟨1265, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_109 :
    m9t02_05b_odBoxOk 6
      ⟨1297, 1329, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_110 :
    m9t02_05b_odBoxOk 6
      ⟨1329, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_111 :
    m9t02_05b_odBoxOk 6
      ⟨1361, 1393, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_112 :
    m9t02_05b_odBoxOk 6
      ⟨1393, 1425, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_113 :
    m9t02_05b_odBoxOk 6
      ⟨1425, 1489, 64, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_114 :
    m9t02_05b_odBoxOk 6
      ⟨1489, 1553, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_115 :
    m9t02_05b_odBoxOk 6
      ⟨1553, 1617, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_116 :
    m9t02_05b_odBoxOk 6
      ⟨1617, 1681, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_117 :
    m9t02_05b_odBoxOk 6
      ⟨1681, 1745, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_118 :
    m9t02_05b_odBoxOk 6
      ⟨1745, 1809, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_119 :
    m9t02_05b_odBoxOk 6
      ⟨1809, 1873, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_120 :
    m9t02_05b_odBoxOk 6
      ⟨1873, 1937, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_121 :
    m9t02_05b_odBoxOk 6
      ⟨1937, 2001, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_122 :
    m9t02_05b_odBoxOk 6
      ⟨2001, 2065, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_123 :
    m9t02_05b_odBoxOk 6
      ⟨2065, 2129, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_124 :
    m9t02_05b_odBoxOk 6
      ⟨2129, 2193, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_125 :
    m9t02_05b_odBoxOk 6
      ⟨2193, 2257, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_126 :
    m9t02_05b_odBoxOk 6
      ⟨2257, 2321, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_127 :
    m9t02_05b_odBoxOk 6
      ⟨2321, 2449, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_128 :
    m9t02_05b_odBoxOk 6
      ⟨2449, 2577, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_129 :
    m9t02_05b_odBoxOk 6
      ⟨2577, 2705, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_130 :
    m9t02_05b_odBoxOk 6
      ⟨2705, 2833, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_131 :
    m9t02_05b_odBoxOk 6
      ⟨5666, 5905, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_132 :
    m9t02_05b_odBoxOk 6
      ⟨5905, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_05b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      721 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      7 1 (m9t02_05b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_59 <|
  hr
private theorem m9t02_05b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      1873 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      721 64 (m9t02_05b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_119 <|
  hr
private theorem m9t02_05b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      1873 64 m9t02_05b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_05b_od6_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_05b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_05b_pPos m9t02_05b_pNeg m9t02_05b_pPosCol m9t02_05b_pNegCol
      1033 1034 2773 2774 2000 6
      48 1
      7 1 m9t02_05b_od6_boxes = true :=
  m9t02_05b_od6_ok_s0 <|
  m9t02_05b_od6_ok_s1 <|
  m9t02_05b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
