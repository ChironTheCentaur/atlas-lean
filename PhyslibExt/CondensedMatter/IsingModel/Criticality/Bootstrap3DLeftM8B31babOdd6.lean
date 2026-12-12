/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31babCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.3575,1.35875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_31bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31bab_od6_0 :
    m8b_31bab_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_1 :
    m8b_31bab_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_2 :
    m8b_31bab_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_3 :
    m8b_31bab_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_4 :
    m8b_31bab_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_5 :
    m8b_31bab_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_6 :
    m8b_31bab_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_7 :
    m8b_31bab_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_8 :
    m8b_31bab_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_9 :
    m8b_31bab_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_10 :
    m8b_31bab_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_11 :
    m8b_31bab_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_12 :
    m8b_31bab_odBoxOk 6
      ⟨477, 478, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_13 :
    m8b_31bab_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_14 :
    m8b_31bab_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_15 :
    m8b_31bab_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_16 :
    m8b_31bab_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_17 :
    m8b_31bab_odBoxOk 6
      ⟨482, 483, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_18 :
    m8b_31bab_odBoxOk 6
      ⟨966, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_19 :
    m8b_31bab_odBoxOk 6
      ⟨967, 968, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_20 :
    m8b_31bab_odBoxOk 6
      ⟨968, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_21 :
    m8b_31bab_odBoxOk 6
      ⟨969, 970, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_22 :
    m8b_31bab_odBoxOk 6
      ⟨970, 971, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_23 :
    m8b_31bab_odBoxOk 6
      ⟨971, 972, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_24 :
    m8b_31bab_odBoxOk 6
      ⟨972, 973, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_25 :
    m8b_31bab_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_26 :
    m8b_31bab_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_27 :
    m8b_31bab_odBoxOk 6
      ⟨975, 976, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_28 :
    m8b_31bab_odBoxOk 6
      ⟨976, 977, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_29 :
    m8b_31bab_odBoxOk 6
      ⟨977, 978, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_30 :
    m8b_31bab_odBoxOk 6
      ⟨489, 490, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_31 :
    m8b_31bab_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_32 :
    m8b_31bab_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_33 :
    m8b_31bab_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_34 :
    m8b_31bab_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_35 :
    m8b_31bab_odBoxOk 6
      ⟨494, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_36 :
    m8b_31bab_odBoxOk 6
      ⟨495, 496, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_37 :
    m8b_31bab_odBoxOk 6
      ⟨496, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_38 :
    m8b_31bab_odBoxOk 6
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_39 :
    m8b_31bab_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_40 :
    m8b_31bab_odBoxOk 6
      ⟨501, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_41 :
    m8b_31bab_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_42 :
    m8b_31bab_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_43 :
    m8b_31bab_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_44 :
    m8b_31bab_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_45 :
    m8b_31bab_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_46 :
    m8b_31bab_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_47 :
    m8b_31bab_odBoxOk 6
      ⟨515, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_48 :
    m8b_31bab_odBoxOk 6
      ⟨517, 521, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_49 :
    m8b_31bab_odBoxOk 6
      ⟨521, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_50 :
    m8b_31bab_odBoxOk 6
      ⟨525, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_51 :
    m8b_31bab_odBoxOk 6
      ⟨529, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_52 :
    m8b_31bab_odBoxOk 6
      ⟨533, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_53 :
    m8b_31bab_odBoxOk 6
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_54 :
    m8b_31bab_odBoxOk 6
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_55 :
    m8b_31bab_odBoxOk 6
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_56 :
    m8b_31bab_odBoxOk 6
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_57 :
    m8b_31bab_odBoxOk 6
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_58 :
    m8b_31bab_odBoxOk 6
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_59 :
    m8b_31bab_odBoxOk 6
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_60 :
    m8b_31bab_odBoxOk 6
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_61 :
    m8b_31bab_odBoxOk 6
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_62 :
    m8b_31bab_odBoxOk 6
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_63 :
    m8b_31bab_odBoxOk 6
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_64 :
    m8b_31bab_odBoxOk 6
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_65 :
    m8b_31bab_odBoxOk 6
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_66 :
    m8b_31bab_odBoxOk 6
      ⟨589, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_67 :
    m8b_31bab_odBoxOk 6
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_68 :
    m8b_31bab_odBoxOk 6
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_69 :
    m8b_31bab_odBoxOk 6
      ⟨601, 609, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_70 :
    m8b_31bab_odBoxOk 6
      ⟨609, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_71 :
    m8b_31bab_odBoxOk 6
      ⟨617, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_72 :
    m8b_31bab_odBoxOk 6
      ⟨625, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_73 :
    m8b_31bab_odBoxOk 6
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_74 :
    m8b_31bab_odBoxOk 6
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_75 :
    m8b_31bab_odBoxOk 6
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_76 :
    m8b_31bab_odBoxOk 6
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_77 :
    m8b_31bab_odBoxOk 6
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_78 :
    m8b_31bab_odBoxOk 6
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_79 :
    m8b_31bab_odBoxOk 6
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_80 :
    m8b_31bab_odBoxOk 6
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_81 :
    m8b_31bab_odBoxOk 6
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_82 :
    m8b_31bab_odBoxOk 6
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_83 :
    m8b_31bab_odBoxOk 6
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_84 :
    m8b_31bab_odBoxOk 6
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_85 :
    m8b_31bab_odBoxOk 6
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_86 :
    m8b_31bab_odBoxOk 6
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_87 :
    m8b_31bab_odBoxOk 6
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_88 :
    m8b_31bab_odBoxOk 6
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_89 :
    m8b_31bab_odBoxOk 6
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_90 :
    m8b_31bab_odBoxOk 6
      ⟨769, 777, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_91 :
    m8b_31bab_odBoxOk 6
      ⟨777, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_92 :
    m8b_31bab_odBoxOk 6
      ⟨785, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_93 :
    m8b_31bab_odBoxOk 6
      ⟨793, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_94 :
    m8b_31bab_odBoxOk 6
      ⟨801, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_95 :
    m8b_31bab_odBoxOk 6
      ⟨809, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_96 :
    m8b_31bab_odBoxOk 6
      ⟨817, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_97 :
    m8b_31bab_odBoxOk 6
      ⟨825, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_98 :
    m8b_31bab_odBoxOk 6
      ⟨833, 841, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_99 :
    m8b_31bab_odBoxOk 6
      ⟨841, 849, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_100 :
    m8b_31bab_odBoxOk 6
      ⟨849, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_101 :
    m8b_31bab_odBoxOk 6
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_102 :
    m8b_31bab_odBoxOk 6
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_103 :
    m8b_31bab_odBoxOk 6
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_104 :
    m8b_31bab_odBoxOk 6
      ⟨881, 897, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_105 :
    m8b_31bab_odBoxOk 6
      ⟨897, 913, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_106 :
    m8b_31bab_odBoxOk 6
      ⟨913, 929, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_107 :
    m8b_31bab_odBoxOk 6
      ⟨929, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_108 :
    m8b_31bab_odBoxOk 6
      ⟨945, 961, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_109 :
    m8b_31bab_odBoxOk 6
      ⟨961, 977, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_110 :
    m8b_31bab_odBoxOk 6
      ⟨977, 993, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_111 :
    m8b_31bab_odBoxOk 6
      ⟨993, 1009, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_112 :
    m8b_31bab_odBoxOk 6
      ⟨1009, 1025, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_113 :
    m8b_31bab_odBoxOk 6
      ⟨1025, 1041, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_114 :
    m8b_31bab_odBoxOk 6
      ⟨1041, 1057, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_115 :
    m8b_31bab_odBoxOk 6
      ⟨1057, 1073, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_116 :
    m8b_31bab_odBoxOk 6
      ⟨1073, 1089, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_117 :
    m8b_31bab_odBoxOk 6
      ⟨1089, 1105, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_118 :
    m8b_31bab_odBoxOk 6
      ⟨1105, 1121, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_119 :
    m8b_31bab_odBoxOk 6
      ⟨1121, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_120 :
    m8b_31bab_odBoxOk 6
      ⟨1137, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_121 :
    m8b_31bab_odBoxOk 6
      ⟨1153, 1185, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_122 :
    m8b_31bab_odBoxOk 6
      ⟨1185, 1217, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_123 :
    m8b_31bab_odBoxOk 6
      ⟨1217, 1249, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_124 :
    m8b_31bab_odBoxOk 6
      ⟨1249, 1281, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_125 :
    m8b_31bab_odBoxOk 6
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_126 :
    m8b_31bab_odBoxOk 6
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_127 :
    m8b_31bab_odBoxOk 6
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_128 :
    m8b_31bab_odBoxOk 6
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_129 :
    m8b_31bab_odBoxOk 6
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_130 :
    m8b_31bab_odBoxOk 6
      ⟨1441, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_131 :
    m8b_31bab_odBoxOk 6
      ⟨1473, 1505, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_132 :
    m8b_31bab_odBoxOk 6
      ⟨1505, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_133 :
    m8b_31bab_odBoxOk 6
      ⟨1537, 1569, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_134 :
    m8b_31bab_odBoxOk 6
      ⟨1569, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_135 :
    m8b_31bab_odBoxOk 6
      ⟨1601, 1633, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_136 :
    m8b_31bab_odBoxOk 6
      ⟨1633, 1697, 64, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_137 :
    m8b_31bab_odBoxOk 6
      ⟨1697, 1761, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_138 :
    m8b_31bab_odBoxOk 6
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_139 :
    m8b_31bab_odBoxOk 6
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_140 :
    m8b_31bab_odBoxOk 6
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_141 :
    m8b_31bab_odBoxOk 6
      ⟨1953, 2017, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_142 :
    m8b_31bab_odBoxOk 6
      ⟨2017, 2081, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_143 :
    m8b_31bab_odBoxOk 6
      ⟨2081, 2145, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_144 :
    m8b_31bab_odBoxOk 6
      ⟨2145, 2209, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_145 :
    m8b_31bab_odBoxOk 6
      ⟨2209, 2273, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_146 :
    m8b_31bab_odBoxOk 6
      ⟨2273, 2337, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_147 :
    m8b_31bab_odBoxOk 6
      ⟨2337, 2401, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_148 :
    m8b_31bab_odBoxOk 6
      ⟨2401, 2465, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_149 :
    m8b_31bab_odBoxOk 6
      ⟨2465, 2529, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_150 :
    m8b_31bab_odBoxOk 6
      ⟨2529, 2657, 64, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_151 :
    m8b_31bab_odBoxOk 6
      ⟨2657, 2785, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_152 :
    m8b_31bab_odBoxOk 6
      ⟨2785, 2913, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_153 :
    m8b_31bab_odBoxOk 6
      ⟨5826, 5985, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_154 :
    m8b_31bab_odBoxOk 6
      ⟨5985, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      565 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      7 1 (m8b_31bab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_59 <|
  hr
private theorem m8b_31bab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      1137 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      565 64 (m8b_31bab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_119 <|
  hr
private theorem m8b_31bab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      1137 64 m8b_31bab_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bab_od6_154 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31bab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bab_pPos m8b_31bab_pNeg m8b_31bab_pPosCol m8b_31bab_pNegCol
      2066 2068 5430 5435 4000 6
      48 1
      7 1 m8b_31bab_od6_boxes = true :=
  m8b_31bab_od6_ok_s0 <|
  m8b_31bab_od6_ok_s1 <|
  m8b_31bab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
