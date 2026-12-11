/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 6 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od6_0 :
    sms2_00_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_1 :
    sms2_00_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_2 :
    sms2_00_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_3 :
    sms2_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_4 :
    sms2_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_5 :
    sms2_00_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_6 :
    sms2_00_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_7 :
    sms2_00_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_8 :
    sms2_00_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_9 :
    sms2_00_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_10 :
    sms2_00_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_11 :
    sms2_00_odBoxOk 6
      ⟨243, 244, 32, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_12 :
    sms2_00_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_13 :
    sms2_00_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_14 :
    sms2_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_15 :
    sms2_00_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_16 :
    sms2_00_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_17 :
    sms2_00_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_18 :
    sms2_00_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_19 :
    sms2_00_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_20 :
    sms2_00_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_21 :
    sms2_00_odBoxOk 6
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_22 :
    sms2_00_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_23 :
    sms2_00_odBoxOk 6
      ⟨501, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_24 :
    sms2_00_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_25 :
    sms2_00_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_26 :
    sms2_00_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_27 :
    sms2_00_odBoxOk 6
      ⟨509, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_28 :
    sms2_00_odBoxOk 6
      ⟨513, 517, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_29 :
    sms2_00_odBoxOk 6
      ⟨517, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_30 :
    sms2_00_odBoxOk 6
      ⟨521, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_31 :
    sms2_00_odBoxOk 6
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_32 :
    sms2_00_odBoxOk 6
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_33 :
    sms2_00_odBoxOk 6
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_34 :
    sms2_00_odBoxOk 6
      ⟨537, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_35 :
    sms2_00_odBoxOk 6
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_36 :
    sms2_00_odBoxOk 6
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_37 :
    sms2_00_odBoxOk 6
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_38 :
    sms2_00_odBoxOk 6
      ⟨553, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_39 :
    sms2_00_odBoxOk 6
      ⟨561, 569, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_40 :
    sms2_00_odBoxOk 6
      ⟨569, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_41 :
    sms2_00_odBoxOk 6
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_42 :
    sms2_00_odBoxOk 6
      ⟨585, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_43 :
    sms2_00_odBoxOk 6
      ⟨593, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_44 :
    sms2_00_odBoxOk 6
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_45 :
    sms2_00_odBoxOk 6
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_46 :
    sms2_00_odBoxOk 6
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_47 :
    sms2_00_odBoxOk 6
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_48 :
    sms2_00_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_49 :
    sms2_00_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_50 :
    sms2_00_odBoxOk 6
      ⟨649, 657, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_51 :
    sms2_00_odBoxOk 6
      ⟨657, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_52 :
    sms2_00_odBoxOk 6
      ⟨665, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_53 :
    sms2_00_odBoxOk 6
      ⟨673, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_54 :
    sms2_00_odBoxOk 6
      ⟨681, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_55 :
    sms2_00_odBoxOk 6
      ⟨689, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_56 :
    sms2_00_odBoxOk 6
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_57 :
    sms2_00_odBoxOk 6
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_58 :
    sms2_00_odBoxOk 6
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_59 :
    sms2_00_odBoxOk 6
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_60 :
    sms2_00_odBoxOk 6
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_61 :
    sms2_00_odBoxOk 6
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_62 :
    sms2_00_odBoxOk 6
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_63 :
    sms2_00_odBoxOk 6
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_64 :
    sms2_00_odBoxOk 6
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_65 :
    sms2_00_odBoxOk 6
      ⟨729, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_66 :
    sms2_00_odBoxOk 6
      ⟨733, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_67 :
    sms2_00_odBoxOk 6
      ⟨737, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_68 :
    sms2_00_odBoxOk 6
      ⟨741, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_69 :
    sms2_00_odBoxOk 6
      ⟨745, 749, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_70 :
    sms2_00_odBoxOk 6
      ⟨749, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_71 :
    sms2_00_odBoxOk 6
      ⟨753, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_72 :
    sms2_00_odBoxOk 6
      ⟨757, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_73 :
    sms2_00_odBoxOk 6
      ⟨761, 765, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_74 :
    sms2_00_odBoxOk 6
      ⟨765, 769, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_75 :
    sms2_00_odBoxOk 6
      ⟨769, 773, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_76 :
    sms2_00_odBoxOk 6
      ⟨773, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_77 :
    sms2_00_odBoxOk 6
      ⟨777, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_78 :
    sms2_00_odBoxOk 6
      ⟨781, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_79 :
    sms2_00_odBoxOk 6
      ⟨785, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_80 :
    sms2_00_odBoxOk 6
      ⟨789, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_81 :
    sms2_00_odBoxOk 6
      ⟨793, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_82 :
    sms2_00_odBoxOk 6
      ⟨797, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_83 :
    sms2_00_odBoxOk 6
      ⟨801, 809, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_84 :
    sms2_00_odBoxOk 6
      ⟨809, 817, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_85 :
    sms2_00_odBoxOk 6
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_86 :
    sms2_00_odBoxOk 6
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_87 :
    sms2_00_odBoxOk 6
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_88 :
    sms2_00_odBoxOk 6
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_89 :
    sms2_00_odBoxOk 6
      ⟨849, 857, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_90 :
    sms2_00_odBoxOk 6
      ⟨857, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_91 :
    sms2_00_odBoxOk 6
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_92 :
    sms2_00_odBoxOk 6
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_93 :
    sms2_00_odBoxOk 6
      ⟨881, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_94 :
    sms2_00_odBoxOk 6
      ⟨889, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_95 :
    sms2_00_odBoxOk 6
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_96 :
    sms2_00_odBoxOk 6
      ⟨921, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_97 :
    sms2_00_odBoxOk 6
      ⟨937, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_98 :
    sms2_00_odBoxOk 6
      ⟨953, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_99 :
    sms2_00_odBoxOk 6
      ⟨969, 985, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_100 :
    sms2_00_odBoxOk 6
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_101 :
    sms2_00_odBoxOk 6
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_102 :
    sms2_00_odBoxOk 6
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_103 :
    sms2_00_odBoxOk 6
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_104 :
    sms2_00_odBoxOk 6
      ⟨1049, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_105 :
    sms2_00_odBoxOk 6
      ⟨1065, 1081, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_106 :
    sms2_00_odBoxOk 6
      ⟨1081, 1113, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_107 :
    sms2_00_odBoxOk 6
      ⟨1113, 1145, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_108 :
    sms2_00_odBoxOk 6
      ⟨1145, 1177, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_109 :
    sms2_00_odBoxOk 6
      ⟨1177, 1209, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_110 :
    sms2_00_odBoxOk 6
      ⟨1209, 1241, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_111 :
    sms2_00_odBoxOk 6
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_112 :
    sms2_00_odBoxOk 6
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_113 :
    sms2_00_odBoxOk 6
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_114 :
    sms2_00_odBoxOk 6
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_115 :
    sms2_00_odBoxOk 6
      ⟨1369, 1401, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_116 :
    sms2_00_odBoxOk 6
      ⟨1401, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_117 :
    sms2_00_odBoxOk 6
      ⟨1433, 1465, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_118 :
    sms2_00_odBoxOk 6
      ⟨1465, 1497, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_119 :
    sms2_00_odBoxOk 6
      ⟨1497, 1561, 64, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_120 :
    sms2_00_odBoxOk 6
      ⟨1561, 1625, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_121 :
    sms2_00_odBoxOk 6
      ⟨1625, 1689, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_122 :
    sms2_00_odBoxOk 6
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_123 :
    sms2_00_odBoxOk 6
      ⟨1753, 1817, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_124 :
    sms2_00_odBoxOk 6
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_125 :
    sms2_00_odBoxOk 6
      ⟨1881, 1945, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_126 :
    sms2_00_odBoxOk 6
      ⟨1945, 2009, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_127 :
    sms2_00_odBoxOk 6
      ⟨2009, 2073, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_128 :
    sms2_00_odBoxOk 6
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_129 :
    sms2_00_odBoxOk 6
      ⟨2137, 2201, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_130 :
    sms2_00_odBoxOk 6
      ⟨2201, 2265, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_131 :
    sms2_00_odBoxOk 6
      ⟨2265, 2329, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_132 :
    sms2_00_odBoxOk 6
      ⟨2329, 2393, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_133 :
    sms2_00_odBoxOk 6
      ⟨2393, 2521, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_134 :
    sms2_00_odBoxOk 6
      ⟨2521, 2649, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_135 :
    sms2_00_odBoxOk 6
      ⟨2649, 2777, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_136 :
    sms2_00_odBoxOk 6
      ⟨2777, 2905, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_137 :
    sms2_00_odBoxOk 6
      ⟨2905, 3072, 64, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      709 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      7 1 (sms2_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_59 <|
  hr
private theorem sms2_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      1561 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      709 64 (sms2_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_119 <|
  hr
private theorem sms2_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      1561 64 sms2_00_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od6_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 6
      48 1
      7 1 sms2_00_od6_boxes = true :=
  sms2_00_od6_ok_s0 <|
  sms2_00_od6_ok_s1 <|
  sms2_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
