/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103bCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.36575,1.3665]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hr1_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03b_od2_0 :
    m7hr1_03b_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_1 :
    m7hr1_03b_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_2 :
    m7hr1_03b_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_3 :
    m7hr1_03b_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_4 :
    m7hr1_03b_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_5 :
    m7hr1_03b_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_6 :
    m7hr1_03b_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_7 :
    m7hr1_03b_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_8 :
    m7hr1_03b_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_9 :
    m7hr1_03b_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_10 :
    m7hr1_03b_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_11 :
    m7hr1_03b_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_12 :
    m7hr1_03b_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_13 :
    m7hr1_03b_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_14 :
    m7hr1_03b_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_15 :
    m7hr1_03b_odBoxOk 2
      ⟨228, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_16 :
    m7hr1_03b_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_17 :
    m7hr1_03b_odBoxOk 2
      ⟨230, 231, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_18 :
    m7hr1_03b_odBoxOk 2
      ⟨231, 232, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_19 :
    m7hr1_03b_odBoxOk 2
      ⟨232, 233, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_20 :
    m7hr1_03b_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_21 :
    m7hr1_03b_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_22 :
    m7hr1_03b_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_23 :
    m7hr1_03b_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_24 :
    m7hr1_03b_odBoxOk 2
      ⟨470, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_25 :
    m7hr1_03b_odBoxOk 2
      ⟨471, 472, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_26 :
    m7hr1_03b_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_27 :
    m7hr1_03b_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_28 :
    m7hr1_03b_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_29 :
    m7hr1_03b_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_30 :
    m7hr1_03b_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_31 :
    m7hr1_03b_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_32 :
    m7hr1_03b_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_33 :
    m7hr1_03b_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_34 :
    m7hr1_03b_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_35 :
    m7hr1_03b_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_36 :
    m7hr1_03b_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_37 :
    m7hr1_03b_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_38 :
    m7hr1_03b_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_39 :
    m7hr1_03b_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_40 :
    m7hr1_03b_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_41 :
    m7hr1_03b_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_42 :
    m7hr1_03b_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_43 :
    m7hr1_03b_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_44 :
    m7hr1_03b_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_45 :
    m7hr1_03b_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_46 :
    m7hr1_03b_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_47 :
    m7hr1_03b_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_48 :
    m7hr1_03b_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_49 :
    m7hr1_03b_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_50 :
    m7hr1_03b_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_51 :
    m7hr1_03b_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_52 :
    m7hr1_03b_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_53 :
    m7hr1_03b_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_54 :
    m7hr1_03b_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_55 :
    m7hr1_03b_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_56 :
    m7hr1_03b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_57 :
    m7hr1_03b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_58 :
    m7hr1_03b_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_59 :
    m7hr1_03b_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_60 :
    m7hr1_03b_odBoxOk 2
      ⟨506, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_61 :
    m7hr1_03b_odBoxOk 2
      ⟨507, 508, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_62 :
    m7hr1_03b_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_63 :
    m7hr1_03b_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_64 :
    m7hr1_03b_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_65 :
    m7hr1_03b_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_66 :
    m7hr1_03b_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_67 :
    m7hr1_03b_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_68 :
    m7hr1_03b_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_69 :
    m7hr1_03b_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_70 :
    m7hr1_03b_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_71 :
    m7hr1_03b_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_72 :
    m7hr1_03b_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_73 :
    m7hr1_03b_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_74 :
    m7hr1_03b_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_75 :
    m7hr1_03b_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_76 :
    m7hr1_03b_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_77 :
    m7hr1_03b_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_78 :
    m7hr1_03b_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_79 :
    m7hr1_03b_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_80 :
    m7hr1_03b_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_81 :
    m7hr1_03b_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_82 :
    m7hr1_03b_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_83 :
    m7hr1_03b_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_84 :
    m7hr1_03b_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_85 :
    m7hr1_03b_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_86 :
    m7hr1_03b_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_87 :
    m7hr1_03b_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_88 :
    m7hr1_03b_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_89 :
    m7hr1_03b_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_90 :
    m7hr1_03b_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_91 :
    m7hr1_03b_odBoxOk 2
      ⟨537, 538, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_92 :
    m7hr1_03b_odBoxOk 2
      ⟨538, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_93 :
    m7hr1_03b_odBoxOk 2
      ⟨539, 540, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_94 :
    m7hr1_03b_odBoxOk 2
      ⟨540, 541, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_95 :
    m7hr1_03b_odBoxOk 2
      ⟨541, 542, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_96 :
    m7hr1_03b_odBoxOk 2
      ⟨542, 543, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_97 :
    m7hr1_03b_odBoxOk 2
      ⟨1086, 1087, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_98 :
    m7hr1_03b_odBoxOk 2
      ⟨1087, 1088, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_99 :
    m7hr1_03b_odBoxOk 2
      ⟨1088, 1089, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_100 :
    m7hr1_03b_odBoxOk 2
      ⟨1089, 1090, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_101 :
    m7hr1_03b_odBoxOk 2
      ⟨1090, 1091, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_102 :
    m7hr1_03b_odBoxOk 2
      ⟨1091, 1092, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_103 :
    m7hr1_03b_odBoxOk 2
      ⟨1092, 1093, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_104 :
    m7hr1_03b_odBoxOk 2
      ⟨1093, 1094, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_105 :
    m7hr1_03b_odBoxOk 2
      ⟨1094, 1095, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_106 :
    m7hr1_03b_odBoxOk 2
      ⟨1095, 1096, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_107 :
    m7hr1_03b_odBoxOk 2
      ⟨1096, 1097, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_108 :
    m7hr1_03b_odBoxOk 2
      ⟨1097, 1098, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_109 :
    m7hr1_03b_odBoxOk 2
      ⟨1098, 1099, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_110 :
    m7hr1_03b_odBoxOk 2
      ⟨1099, 1100, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_111 :
    m7hr1_03b_odBoxOk 2
      ⟨1100, 1101, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_112 :
    m7hr1_03b_odBoxOk 2
      ⟨1101, 1102, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_113 :
    m7hr1_03b_odBoxOk 2
      ⟨1102, 1103, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_114 :
    m7hr1_03b_odBoxOk 2
      ⟨1103, 1104, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_115 :
    m7hr1_03b_odBoxOk 2
      ⟨1104, 1105, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_116 :
    m7hr1_03b_odBoxOk 2
      ⟨1105, 1106, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_117 :
    m7hr1_03b_odBoxOk 2
      ⟨1106, 1107, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_118 :
    m7hr1_03b_odBoxOk 2
      ⟨1107, 1108, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_119 :
    m7hr1_03b_odBoxOk 2
      ⟨1108, 1109, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_120 :
    m7hr1_03b_odBoxOk 2
      ⟨1109, 1110, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_121 :
    m7hr1_03b_odBoxOk 2
      ⟨1110, 1111, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_122 :
    m7hr1_03b_odBoxOk 2
      ⟨1111, 1113, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_123 :
    m7hr1_03b_odBoxOk 2
      ⟨1113, 1115, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_124 :
    m7hr1_03b_odBoxOk 2
      ⟨1115, 1117, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_125 :
    m7hr1_03b_odBoxOk 2
      ⟨1117, 1119, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_126 :
    m7hr1_03b_odBoxOk 2
      ⟨1119, 1121, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_127 :
    m7hr1_03b_odBoxOk 2
      ⟨1121, 1123, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_128 :
    m7hr1_03b_odBoxOk 2
      ⟨1123, 1125, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_129 :
    m7hr1_03b_odBoxOk 2
      ⟨1125, 1127, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_130 :
    m7hr1_03b_odBoxOk 2
      ⟨1127, 1129, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_131 :
    m7hr1_03b_odBoxOk 2
      ⟨1129, 1131, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_132 :
    m7hr1_03b_odBoxOk 2
      ⟨1131, 1133, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_133 :
    m7hr1_03b_odBoxOk 2
      ⟨1133, 1135, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_134 :
    m7hr1_03b_odBoxOk 2
      ⟨1135, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_135 :
    m7hr1_03b_odBoxOk 2
      ⟨1137, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_136 :
    m7hr1_03b_odBoxOk 2
      ⟨1139, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_137 :
    m7hr1_03b_odBoxOk 2
      ⟨1141, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_138 :
    m7hr1_03b_odBoxOk 2
      ⟨1143, 1147, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_139 :
    m7hr1_03b_odBoxOk 2
      ⟨1147, 1151, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_140 :
    m7hr1_03b_odBoxOk 2
      ⟨1151, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_141 :
    m7hr1_03b_odBoxOk 2
      ⟨1155, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_142 :
    m7hr1_03b_odBoxOk 2
      ⟨1159, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_143 :
    m7hr1_03b_odBoxOk 2
      ⟨1163, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_144 :
    m7hr1_03b_odBoxOk 2
      ⟨1167, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_145 :
    m7hr1_03b_odBoxOk 2
      ⟨1171, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_146 :
    m7hr1_03b_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_147 :
    m7hr1_03b_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_148 :
    m7hr1_03b_odBoxOk 2
      ⟨1183, 1187, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_149 :
    m7hr1_03b_odBoxOk 2
      ⟨1187, 1191, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_150 :
    m7hr1_03b_odBoxOk 2
      ⟨1191, 1195, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_151 :
    m7hr1_03b_odBoxOk 2
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_152 :
    m7hr1_03b_odBoxOk 2
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_153 :
    m7hr1_03b_odBoxOk 2
      ⟨1203, 1207, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_154 :
    m7hr1_03b_odBoxOk 2
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_155 :
    m7hr1_03b_odBoxOk 2
      ⟨1211, 1215, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_156 :
    m7hr1_03b_odBoxOk 2
      ⟨1215, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_157 :
    m7hr1_03b_odBoxOk 2
      ⟨1223, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_158 :
    m7hr1_03b_odBoxOk 2
      ⟨1231, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_159 :
    m7hr1_03b_odBoxOk 2
      ⟨1239, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_160 :
    m7hr1_03b_odBoxOk 2
      ⟨1247, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_161 :
    m7hr1_03b_odBoxOk 2
      ⟨1255, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_162 :
    m7hr1_03b_odBoxOk 2
      ⟨1263, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_163 :
    m7hr1_03b_odBoxOk 2
      ⟨1271, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_164 :
    m7hr1_03b_odBoxOk 2
      ⟨1279, 1287, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_165 :
    m7hr1_03b_odBoxOk 2
      ⟨1287, 1295, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_166 :
    m7hr1_03b_odBoxOk 2
      ⟨1295, 1303, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_167 :
    m7hr1_03b_odBoxOk 2
      ⟨1303, 1311, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_168 :
    m7hr1_03b_odBoxOk 2
      ⟨1311, 1319, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_169 :
    m7hr1_03b_odBoxOk 2
      ⟨1319, 1327, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_170 :
    m7hr1_03b_odBoxOk 2
      ⟨1327, 1335, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_171 :
    m7hr1_03b_odBoxOk 2
      ⟨1335, 1343, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_172 :
    m7hr1_03b_odBoxOk 2
      ⟨1343, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_173 :
    m7hr1_03b_odBoxOk 2
      ⟨1351, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_174 :
    m7hr1_03b_odBoxOk 2
      ⟨1359, 1367, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_175 :
    m7hr1_03b_odBoxOk 2
      ⟨1367, 1375, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_176 :
    m7hr1_03b_odBoxOk 2
      ⟨1375, 1383, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_177 :
    m7hr1_03b_odBoxOk 2
      ⟨1383, 1391, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_178 :
    m7hr1_03b_odBoxOk 2
      ⟨1391, 1399, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_179 :
    m7hr1_03b_odBoxOk 2
      ⟨1399, 1407, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_180 :
    m7hr1_03b_odBoxOk 2
      ⟨1407, 1415, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_181 :
    m7hr1_03b_odBoxOk 2
      ⟨1415, 1423, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_182 :
    m7hr1_03b_odBoxOk 2
      ⟨1423, 1431, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_183 :
    m7hr1_03b_odBoxOk 2
      ⟨1431, 1439, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_184 :
    m7hr1_03b_odBoxOk 2
      ⟨1439, 1447, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_185 :
    m7hr1_03b_odBoxOk 2
      ⟨1447, 1455, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_186 :
    m7hr1_03b_odBoxOk 2
      ⟨1455, 1463, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_187 :
    m7hr1_03b_odBoxOk 2
      ⟨1463, 1471, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_188 :
    m7hr1_03b_odBoxOk 2
      ⟨1471, 1479, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_189 :
    m7hr1_03b_odBoxOk 2
      ⟨1479, 1487, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_190 :
    m7hr1_03b_odBoxOk 2
      ⟨1487, 1495, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_191 :
    m7hr1_03b_odBoxOk 2
      ⟨1495, 1503, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_192 :
    m7hr1_03b_odBoxOk 2
      ⟨1503, 1511, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_193 :
    m7hr1_03b_odBoxOk 2
      ⟨1511, 1519, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_194 :
    m7hr1_03b_odBoxOk 2
      ⟨1519, 1527, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_195 :
    m7hr1_03b_odBoxOk 2
      ⟨1527, 1535, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_196 :
    m7hr1_03b_odBoxOk 2
      ⟨1535, 1543, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_197 :
    m7hr1_03b_odBoxOk 2
      ⟨1543, 1551, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_198 :
    m7hr1_03b_odBoxOk 2
      ⟨1551, 1559, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_199 :
    m7hr1_03b_odBoxOk 2
      ⟨1559, 1567, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_200 :
    m7hr1_03b_odBoxOk 2
      ⟨1567, 1575, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_201 :
    m7hr1_03b_odBoxOk 2
      ⟨1575, 1583, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_202 :
    m7hr1_03b_odBoxOk 2
      ⟨1583, 1591, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_203 :
    m7hr1_03b_odBoxOk 2
      ⟨1591, 1599, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_204 :
    m7hr1_03b_odBoxOk 2
      ⟨1599, 1607, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_205 :
    m7hr1_03b_odBoxOk 2
      ⟨1607, 1615, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_206 :
    m7hr1_03b_odBoxOk 2
      ⟨1615, 1623, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_207 :
    m7hr1_03b_odBoxOk 2
      ⟨1623, 1631, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_208 :
    m7hr1_03b_odBoxOk 2
      ⟨1631, 1639, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_209 :
    m7hr1_03b_odBoxOk 2
      ⟨1639, 1647, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_210 :
    m7hr1_03b_odBoxOk 2
      ⟨1647, 1655, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_211 :
    m7hr1_03b_odBoxOk 2
      ⟨1655, 1663, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_212 :
    m7hr1_03b_odBoxOk 2
      ⟨1663, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_213 :
    m7hr1_03b_odBoxOk 2
      ⟨1671, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_214 :
    m7hr1_03b_odBoxOk 2
      ⟨1679, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_215 :
    m7hr1_03b_odBoxOk 2
      ⟨1687, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_216 :
    m7hr1_03b_odBoxOk 2
      ⟨1695, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_217 :
    m7hr1_03b_odBoxOk 2
      ⟨1703, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_218 :
    m7hr1_03b_odBoxOk 2
      ⟨1711, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_219 :
    m7hr1_03b_odBoxOk 2
      ⟨1719, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_220 :
    m7hr1_03b_odBoxOk 2
      ⟨1727, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_221 :
    m7hr1_03b_odBoxOk 2
      ⟨1735, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_222 :
    m7hr1_03b_odBoxOk 2
      ⟨1743, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_223 :
    m7hr1_03b_odBoxOk 2
      ⟨1751, 1759, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_224 :
    m7hr1_03b_odBoxOk 2
      ⟨1759, 1767, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_225 :
    m7hr1_03b_odBoxOk 2
      ⟨1767, 1775, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_226 :
    m7hr1_03b_odBoxOk 2
      ⟨1775, 1783, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_227 :
    m7hr1_03b_odBoxOk 2
      ⟨1783, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_228 :
    m7hr1_03b_odBoxOk 2
      ⟨1791, 1799, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_229 :
    m7hr1_03b_odBoxOk 2
      ⟨1799, 1807, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_230 :
    m7hr1_03b_odBoxOk 2
      ⟨1807, 1815, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_231 :
    m7hr1_03b_odBoxOk 2
      ⟨1815, 1823, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_232 :
    m7hr1_03b_odBoxOk 2
      ⟨1823, 1831, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_233 :
    m7hr1_03b_odBoxOk 2
      ⟨1831, 1839, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_234 :
    m7hr1_03b_odBoxOk 2
      ⟨1839, 1847, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_235 :
    m7hr1_03b_odBoxOk 2
      ⟨1847, 1855, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_236 :
    m7hr1_03b_odBoxOk 2
      ⟨1855, 1863, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_237 :
    m7hr1_03b_odBoxOk 2
      ⟨1863, 1871, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_238 :
    m7hr1_03b_odBoxOk 2
      ⟨1871, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_239 :
    m7hr1_03b_odBoxOk 2
      ⟨1879, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_240 :
    m7hr1_03b_odBoxOk 2
      ⟨1887, 1903, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_241 :
    m7hr1_03b_odBoxOk 2
      ⟨1903, 1919, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_242 :
    m7hr1_03b_odBoxOk 2
      ⟨1919, 1935, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_243 :
    m7hr1_03b_odBoxOk 2
      ⟨1935, 1951, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_244 :
    m7hr1_03b_odBoxOk 2
      ⟨1951, 1967, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_245 :
    m7hr1_03b_odBoxOk 2
      ⟨1967, 1983, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_246 :
    m7hr1_03b_odBoxOk 2
      ⟨1983, 1999, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_247 :
    m7hr1_03b_odBoxOk 2
      ⟨1999, 2015, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_248 :
    m7hr1_03b_odBoxOk 2
      ⟨2015, 2031, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_249 :
    m7hr1_03b_odBoxOk 2
      ⟨2031, 2047, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_250 :
    m7hr1_03b_odBoxOk 2
      ⟨2047, 2063, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_251 :
    m7hr1_03b_odBoxOk 2
      ⟨2063, 2079, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_252 :
    m7hr1_03b_odBoxOk 2
      ⟨2079, 2095, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_253 :
    m7hr1_03b_odBoxOk 2
      ⟨2095, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_254 :
    m7hr1_03b_odBoxOk 2
      ⟨2111, 2143, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_255 :
    m7hr1_03b_odBoxOk 2
      ⟨2143, 2175, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_256 :
    m7hr1_03b_odBoxOk 2
      ⟨2175, 2207, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_257 :
    m7hr1_03b_odBoxOk 2
      ⟨2207, 2239, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_258 :
    m7hr1_03b_odBoxOk 2
      ⟨2239, 2271, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_259 :
    m7hr1_03b_odBoxOk 2
      ⟨2271, 2303, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_260 :
    m7hr1_03b_odBoxOk 2
      ⟨2303, 2335, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_261 :
    m7hr1_03b_odBoxOk 2
      ⟨2335, 2367, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_262 :
    m7hr1_03b_odBoxOk 2
      ⟨2367, 2399, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_263 :
    m7hr1_03b_odBoxOk 2
      ⟨2399, 2431, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_264 :
    m7hr1_03b_odBoxOk 2
      ⟨2431, 2463, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_265 :
    m7hr1_03b_odBoxOk 2
      ⟨2463, 2495, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_266 :
    m7hr1_03b_odBoxOk 2
      ⟨2495, 2527, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_267 :
    m7hr1_03b_odBoxOk 2
      ⟨2527, 2591, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_268 :
    m7hr1_03b_odBoxOk 2
      ⟨2591, 2655, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_269 :
    m7hr1_03b_odBoxOk 2
      ⟨2655, 2719, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_270 :
    m7hr1_03b_odBoxOk 2
      ⟨2719, 2783, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_271 :
    m7hr1_03b_odBoxOk 2
      ⟨2783, 2847, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_272 :
    m7hr1_03b_odBoxOk 2
      ⟨2847, 2911, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_273 :
    m7hr1_03b_odBoxOk 2
      ⟨2911, 2975, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_274 :
    m7hr1_03b_odBoxOk 2
      ⟨2975, 3039, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_275 :
    m7hr1_03b_odBoxOk 2
      ⟨3039, 3103, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_276 :
    m7hr1_03b_odBoxOk 2
      ⟨3103, 3167, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_277 :
    m7hr1_03b_odBoxOk 2
      ⟨3167, 3231, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_278 :
    m7hr1_03b_odBoxOk 2
      ⟨3231, 3295, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_279 :
    m7hr1_03b_odBoxOk 2
      ⟨3295, 3423, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_280 :
    m7hr1_03b_odBoxOk 2
      ⟨3423, 3551, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_281 :
    m7hr1_03b_odBoxOk 2
      ⟨3551, 3679, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_282 :
    m7hr1_03b_odBoxOk 2
      ⟨3679, 3807, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_283 :
    m7hr1_03b_odBoxOk 2
      ⟨3807, 3935, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_284 :
    m7hr1_03b_odBoxOk 2
      ⟨3935, 4063, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_285 :
    m7hr1_03b_odBoxOk 2
      ⟨4063, 4191, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_286 :
    m7hr1_03b_odBoxOk 2
      ⟨4191, 4319, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_287 :
    m7hr1_03b_odBoxOk 2
      ⟨4319, 4447, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_288 :
    m7hr1_03b_odBoxOk 2
      ⟨4447, 4575, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_289 :
    m7hr1_03b_odBoxOk 2
      ⟨4575, 4703, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_290 :
    m7hr1_03b_odBoxOk 2
      ⟨4703, 4959, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_291 :
    m7hr1_03b_odBoxOk 2
      ⟨4959, 5215, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_292 :
    m7hr1_03b_odBoxOk 2
      ⟨5215, 5471, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_293 :
    m7hr1_03b_odBoxOk 2
      ⟨5471, 5727, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_294 :
    m7hr1_03b_odBoxOk 2
      ⟨5727, 5983, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_295 :
    m7hr1_03b_odBoxOk 2
      ⟨5983, 6239, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_296 :
    m7hr1_03b_odBoxOk 2
      ⟨6239, 6495, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_297 :
    m7hr1_03b_odBoxOk 2
      ⟨6495, 6751, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_298 :
    m7hr1_03b_odBoxOk 2
      ⟨6751, 7007, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_299 :
    m7hr1_03b_odBoxOk 2
      ⟨7007, 7263, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_300 :
    m7hr1_03b_odBoxOk 2
      ⟨7263, 7775, 256, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_301 :
    m7hr1_03b_odBoxOk 2
      ⟨7775, 8287, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_302 :
    m7hr1_03b_odBoxOk 2
      ⟨8287, 8799, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_303 :
    m7hr1_03b_odBoxOk 2
      ⟨8799, 9311, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_304 :
    m7hr1_03b_odBoxOk 2
      ⟨9311, 9823, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_305 :
    m7hr1_03b_odBoxOk 2
      ⟨9823, 10335, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_306 :
    m7hr1_03b_odBoxOk 2
      ⟨10335, 10847, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_307 :
    m7hr1_03b_odBoxOk 2
      ⟨10847, 11359, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_308 :
    m7hr1_03b_odBoxOk 2
      ⟨11359, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      506 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      3 1 (m7hr1_03b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_59 <|
  hr
private theorem m7hr1_03b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1109 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      506 128 (m7hr1_03b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_119 <|
  hr
private theorem m7hr1_03b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1407 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1109 256 (m7hr1_03b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_179 <|
  hr
private theorem m7hr1_03b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1887 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1407 256 (m7hr1_03b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_239 <|
  hr
private theorem m7hr1_03b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      7263 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      1887 256 (m7hr1_03b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_299 <|
  hr
private theorem m7hr1_03b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      7263 256 m7hr1_03b_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03b_od2_308 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03b_pPos m7hr1_03b_pNeg m7hr1_03b_pPosCol m7hr1_03b_pNegCol
      2057 2060 5463 5466 4000 2
      48 1
      3 1 m7hr1_03b_od2_boxes = true :=
  m7hr1_03b_od2_ok_s0 <|
  m7hr1_03b_od2_ok_s1 <|
  m7hr1_03b_od2_ok_s2 <|
  m7hr1_03b_od2_ok_s3 <|
  m7hr1_03b_od2_ok_s4 <|
  m7hr1_03b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
