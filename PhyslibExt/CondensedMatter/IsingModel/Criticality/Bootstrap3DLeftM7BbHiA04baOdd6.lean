/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04baCore

/-!
# Mixed Odd Chunk 6 for `[0.5135,0.51425]x[1.363125,1.365]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbha_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_04ba_od6_0 :
    m7bbha_04ba_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_1 :
    m7bbha_04ba_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_2 :
    m7bbha_04ba_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_3 :
    m7bbha_04ba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_4 :
    m7bbha_04ba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_5 :
    m7bbha_04ba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_6 :
    m7bbha_04ba_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_7 :
    m7bbha_04ba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_8 :
    m7bbha_04ba_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_9 :
    m7bbha_04ba_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_10 :
    m7bbha_04ba_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_11 :
    m7bbha_04ba_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_12 :
    m7bbha_04ba_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_13 :
    m7bbha_04ba_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_14 :
    m7bbha_04ba_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_15 :
    m7bbha_04ba_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_16 :
    m7bbha_04ba_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_17 :
    m7bbha_04ba_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_18 :
    m7bbha_04ba_odBoxOk 6
      ⟨495, 497, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_19 :
    m7bbha_04ba_odBoxOk 6
      ⟨497, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_20 :
    m7bbha_04ba_odBoxOk 6
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_21 :
    m7bbha_04ba_odBoxOk 6
      ⟨501, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_22 :
    m7bbha_04ba_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_23 :
    m7bbha_04ba_odBoxOk 6
      ⟨505, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_24 :
    m7bbha_04ba_odBoxOk 6
      ⟨509, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_25 :
    m7bbha_04ba_odBoxOk 6
      ⟨513, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_26 :
    m7bbha_04ba_odBoxOk 6
      ⟨517, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_27 :
    m7bbha_04ba_odBoxOk 6
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_28 :
    m7bbha_04ba_odBoxOk 6
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_29 :
    m7bbha_04ba_odBoxOk 6
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_30 :
    m7bbha_04ba_odBoxOk 6
      ⟨533, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_31 :
    m7bbha_04ba_odBoxOk 6
      ⟨537, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_32 :
    m7bbha_04ba_odBoxOk 6
      ⟨545, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_33 :
    m7bbha_04ba_odBoxOk 6
      ⟨553, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_34 :
    m7bbha_04ba_odBoxOk 6
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_35 :
    m7bbha_04ba_odBoxOk 6
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_36 :
    m7bbha_04ba_odBoxOk 6
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_37 :
    m7bbha_04ba_odBoxOk 6
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_38 :
    m7bbha_04ba_odBoxOk 6
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_39 :
    m7bbha_04ba_odBoxOk 6
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_40 :
    m7bbha_04ba_odBoxOk 6
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_41 :
    m7bbha_04ba_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_42 :
    m7bbha_04ba_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_43 :
    m7bbha_04ba_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_44 :
    m7bbha_04ba_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_45 :
    m7bbha_04ba_odBoxOk 6
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_46 :
    m7bbha_04ba_odBoxOk 6
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_47 :
    m7bbha_04ba_odBoxOk 6
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_48 :
    m7bbha_04ba_odBoxOk 6
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_49 :
    m7bbha_04ba_odBoxOk 6
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_50 :
    m7bbha_04ba_odBoxOk 6
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_51 :
    m7bbha_04ba_odBoxOk 6
      ⟨697, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_52 :
    m7bbha_04ba_odBoxOk 6
      ⟨705, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_53 :
    m7bbha_04ba_odBoxOk 6
      ⟨713, 721, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_54 :
    m7bbha_04ba_odBoxOk 6
      ⟨721, 729, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_55 :
    m7bbha_04ba_odBoxOk 6
      ⟨729, 737, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_56 :
    m7bbha_04ba_odBoxOk 6
      ⟨737, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_57 :
    m7bbha_04ba_odBoxOk 6
      ⟨741, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_58 :
    m7bbha_04ba_odBoxOk 6
      ⟨745, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_59 :
    m7bbha_04ba_odBoxOk 6
      ⟨749, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_60 :
    m7bbha_04ba_odBoxOk 6
      ⟨753, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_61 :
    m7bbha_04ba_odBoxOk 6
      ⟨757, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_62 :
    m7bbha_04ba_odBoxOk 6
      ⟨761, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_63 :
    m7bbha_04ba_odBoxOk 6
      ⟨765, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_64 :
    m7bbha_04ba_odBoxOk 6
      ⟨769, 773, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_65 :
    m7bbha_04ba_odBoxOk 6
      ⟨773, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_66 :
    m7bbha_04ba_odBoxOk 6
      ⟨777, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_67 :
    m7bbha_04ba_odBoxOk 6
      ⟨781, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_68 :
    m7bbha_04ba_odBoxOk 6
      ⟨785, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_69 :
    m7bbha_04ba_odBoxOk 6
      ⟨789, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_70 :
    m7bbha_04ba_odBoxOk 6
      ⟨793, 801, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_71 :
    m7bbha_04ba_odBoxOk 6
      ⟨801, 809, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_72 :
    m7bbha_04ba_odBoxOk 6
      ⟨809, 817, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_73 :
    m7bbha_04ba_odBoxOk 6
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_74 :
    m7bbha_04ba_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_75 :
    m7bbha_04ba_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_76 :
    m7bbha_04ba_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_77 :
    m7bbha_04ba_odBoxOk 6
      ⟨849, 857, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_78 :
    m7bbha_04ba_odBoxOk 6
      ⟨857, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_79 :
    m7bbha_04ba_odBoxOk 6
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_80 :
    m7bbha_04ba_odBoxOk 6
      ⟨873, 889, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_81 :
    m7bbha_04ba_odBoxOk 6
      ⟨889, 905, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_82 :
    m7bbha_04ba_odBoxOk 6
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_83 :
    m7bbha_04ba_odBoxOk 6
      ⟨921, 937, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_84 :
    m7bbha_04ba_odBoxOk 6
      ⟨937, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_85 :
    m7bbha_04ba_odBoxOk 6
      ⟨953, 969, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_86 :
    m7bbha_04ba_odBoxOk 6
      ⟨969, 985, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_87 :
    m7bbha_04ba_odBoxOk 6
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_88 :
    m7bbha_04ba_odBoxOk 6
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_89 :
    m7bbha_04ba_odBoxOk 6
      ⟨1017, 1049, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_90 :
    m7bbha_04ba_odBoxOk 6
      ⟨1049, 1081, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_91 :
    m7bbha_04ba_odBoxOk 6
      ⟨1081, 1113, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_92 :
    m7bbha_04ba_odBoxOk 6
      ⟨1113, 1145, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_93 :
    m7bbha_04ba_odBoxOk 6
      ⟨1145, 1177, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_94 :
    m7bbha_04ba_odBoxOk 6
      ⟨1177, 1209, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_95 :
    m7bbha_04ba_odBoxOk 6
      ⟨1209, 1241, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_96 :
    m7bbha_04ba_odBoxOk 6
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_97 :
    m7bbha_04ba_odBoxOk 6
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_98 :
    m7bbha_04ba_odBoxOk 6
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_99 :
    m7bbha_04ba_odBoxOk 6
      ⟨1337, 1401, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_100 :
    m7bbha_04ba_odBoxOk 6
      ⟨1401, 1465, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_101 :
    m7bbha_04ba_odBoxOk 6
      ⟨1465, 1529, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_102 :
    m7bbha_04ba_odBoxOk 6
      ⟨1529, 1593, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_103 :
    m7bbha_04ba_odBoxOk 6
      ⟨1593, 1657, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_104 :
    m7bbha_04ba_odBoxOk 6
      ⟨1657, 1721, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_105 :
    m7bbha_04ba_odBoxOk 6
      ⟨1721, 1785, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_106 :
    m7bbha_04ba_odBoxOk 6
      ⟨1785, 1849, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_107 :
    m7bbha_04ba_odBoxOk 6
      ⟨1849, 1913, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_108 :
    m7bbha_04ba_odBoxOk 6
      ⟨1913, 1977, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_109 :
    m7bbha_04ba_odBoxOk 6
      ⟨1977, 2041, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_110 :
    m7bbha_04ba_odBoxOk 6
      ⟨2041, 2169, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_111 :
    m7bbha_04ba_odBoxOk 6
      ⟨2169, 2297, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_112 :
    m7bbha_04ba_odBoxOk 6
      ⟨2297, 2425, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_113 :
    m7bbha_04ba_odBoxOk 6
      ⟨2425, 2553, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_114 :
    m7bbha_04ba_odBoxOk 6
      ⟨2553, 2681, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_115 :
    m7bbha_04ba_odBoxOk 6
      ⟨2681, 2809, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_116 :
    m7bbha_04ba_odBoxOk 6
      ⟨2809, 2937, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_117 :
    m7bbha_04ba_odBoxOk 6
      ⟨2937, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ba_pPos m7bbha_04ba_pNeg m7bbha_04ba_pPosCol m7bbha_04ba_pNegCol
      4108 4114 10905 10920 8000 6
      48 1
      753 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ba_pPos m7bbha_04ba_pNeg m7bbha_04ba_pPosCol m7bbha_04ba_pNegCol
      4108 4114 10905 10920 8000 6
      48 1
      7 1 (m7bbha_04ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_59 <|
  hr
private theorem m7bbha_04ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ba_pPos m7bbha_04ba_pNeg m7bbha_04ba_pPosCol m7bbha_04ba_pNegCol
      4108 4114 10905 10920 8000 6
      48 1
      753 64 m7bbha_04ba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04ba_od6_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbha_04ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04ba_pPos m7bbha_04ba_pNeg m7bbha_04ba_pPosCol m7bbha_04ba_pNegCol
      4108 4114 10905 10920 8000 6
      48 1
      7 1 m7bbha_04ba_od6_boxes = true :=
  m7bbha_04ba_od6_ok_s0 <|
  m7bbha_04ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
