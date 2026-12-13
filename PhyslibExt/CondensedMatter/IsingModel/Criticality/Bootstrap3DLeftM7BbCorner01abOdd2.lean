/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01abCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.3575,1.359375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbco_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01ab_od2_0 :
    m7bbco_01ab_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_1 :
    m7bbco_01ab_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_2 :
    m7bbco_01ab_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_3 :
    m7bbco_01ab_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_4 :
    m7bbco_01ab_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_5 :
    m7bbco_01ab_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_6 :
    m7bbco_01ab_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_7 :
    m7bbco_01ab_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_8 :
    m7bbco_01ab_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_9 :
    m7bbco_01ab_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_10 :
    m7bbco_01ab_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_11 :
    m7bbco_01ab_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_12 :
    m7bbco_01ab_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_13 :
    m7bbco_01ab_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_14 :
    m7bbco_01ab_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_15 :
    m7bbco_01ab_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_16 :
    m7bbco_01ab_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_17 :
    m7bbco_01ab_odBoxOk 2
      ⟨231, 232, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_18 :
    m7bbco_01ab_odBoxOk 2
      ⟨232, 233, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_19 :
    m7bbco_01ab_odBoxOk 2
      ⟨233, 234, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_20 :
    m7bbco_01ab_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_21 :
    m7bbco_01ab_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_22 :
    m7bbco_01ab_odBoxOk 2
      ⟨470, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_23 :
    m7bbco_01ab_odBoxOk 2
      ⟨471, 472, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_24 :
    m7bbco_01ab_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_25 :
    m7bbco_01ab_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_26 :
    m7bbco_01ab_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_27 :
    m7bbco_01ab_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_28 :
    m7bbco_01ab_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_29 :
    m7bbco_01ab_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_30 :
    m7bbco_01ab_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_31 :
    m7bbco_01ab_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_32 :
    m7bbco_01ab_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_33 :
    m7bbco_01ab_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_34 :
    m7bbco_01ab_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_35 :
    m7bbco_01ab_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_36 :
    m7bbco_01ab_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_37 :
    m7bbco_01ab_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_38 :
    m7bbco_01ab_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_39 :
    m7bbco_01ab_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_40 :
    m7bbco_01ab_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_41 :
    m7bbco_01ab_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_42 :
    m7bbco_01ab_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_43 :
    m7bbco_01ab_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_44 :
    m7bbco_01ab_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_45 :
    m7bbco_01ab_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_46 :
    m7bbco_01ab_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_47 :
    m7bbco_01ab_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_48 :
    m7bbco_01ab_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_49 :
    m7bbco_01ab_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_50 :
    m7bbco_01ab_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_51 :
    m7bbco_01ab_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_52 :
    m7bbco_01ab_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_53 :
    m7bbco_01ab_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_54 :
    m7bbco_01ab_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_55 :
    m7bbco_01ab_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_56 :
    m7bbco_01ab_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_57 :
    m7bbco_01ab_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_58 :
    m7bbco_01ab_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_59 :
    m7bbco_01ab_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_60 :
    m7bbco_01ab_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_61 :
    m7bbco_01ab_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_62 :
    m7bbco_01ab_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_63 :
    m7bbco_01ab_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_64 :
    m7bbco_01ab_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_65 :
    m7bbco_01ab_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_66 :
    m7bbco_01ab_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_67 :
    m7bbco_01ab_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_68 :
    m7bbco_01ab_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_69 :
    m7bbco_01ab_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_70 :
    m7bbco_01ab_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_71 :
    m7bbco_01ab_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_72 :
    m7bbco_01ab_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_73 :
    m7bbco_01ab_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_74 :
    m7bbco_01ab_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_75 :
    m7bbco_01ab_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_76 :
    m7bbco_01ab_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_77 :
    m7bbco_01ab_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_78 :
    m7bbco_01ab_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_79 :
    m7bbco_01ab_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_80 :
    m7bbco_01ab_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_81 :
    m7bbco_01ab_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_82 :
    m7bbco_01ab_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_83 :
    m7bbco_01ab_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_84 :
    m7bbco_01ab_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_85 :
    m7bbco_01ab_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_86 :
    m7bbco_01ab_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_87 :
    m7bbco_01ab_odBoxOk 2
      ⟨535, 536, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_88 :
    m7bbco_01ab_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_89 :
    m7bbco_01ab_odBoxOk 2
      ⟨537, 538, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_90 :
    m7bbco_01ab_odBoxOk 2
      ⟨538, 539, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_91 :
    m7bbco_01ab_odBoxOk 2
      ⟨539, 540, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_92 :
    m7bbco_01ab_odBoxOk 2
      ⟨540, 541, 128, 44, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_93 :
    m7bbco_01ab_odBoxOk 2
      ⟨1082, 1083, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_94 :
    m7bbco_01ab_odBoxOk 2
      ⟨1083, 1084, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_95 :
    m7bbco_01ab_odBoxOk 2
      ⟨1084, 1085, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_96 :
    m7bbco_01ab_odBoxOk 2
      ⟨1085, 1086, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_97 :
    m7bbco_01ab_odBoxOk 2
      ⟨1086, 1087, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_98 :
    m7bbco_01ab_odBoxOk 2
      ⟨1087, 1088, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_99 :
    m7bbco_01ab_odBoxOk 2
      ⟨1088, 1089, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_100 :
    m7bbco_01ab_odBoxOk 2
      ⟨1089, 1090, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_101 :
    m7bbco_01ab_odBoxOk 2
      ⟨1090, 1091, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_102 :
    m7bbco_01ab_odBoxOk 2
      ⟨1091, 1092, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_103 :
    m7bbco_01ab_odBoxOk 2
      ⟨1092, 1093, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_104 :
    m7bbco_01ab_odBoxOk 2
      ⟨1093, 1094, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_105 :
    m7bbco_01ab_odBoxOk 2
      ⟨1094, 1095, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_106 :
    m7bbco_01ab_odBoxOk 2
      ⟨1095, 1096, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_107 :
    m7bbco_01ab_odBoxOk 2
      ⟨1096, 1097, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_108 :
    m7bbco_01ab_odBoxOk 2
      ⟨1097, 1098, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_109 :
    m7bbco_01ab_odBoxOk 2
      ⟨1098, 1099, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_110 :
    m7bbco_01ab_odBoxOk 2
      ⟨1099, 1100, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_111 :
    m7bbco_01ab_odBoxOk 2
      ⟨1100, 1101, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_112 :
    m7bbco_01ab_odBoxOk 2
      ⟨1101, 1102, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_113 :
    m7bbco_01ab_odBoxOk 2
      ⟨1102, 1103, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_114 :
    m7bbco_01ab_odBoxOk 2
      ⟨1103, 1104, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_115 :
    m7bbco_01ab_odBoxOk 2
      ⟨1104, 1105, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_116 :
    m7bbco_01ab_odBoxOk 2
      ⟨1105, 1106, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_117 :
    m7bbco_01ab_odBoxOk 2
      ⟨553, 554, 128, 44, 17, 2, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_118 :
    m7bbco_01ab_odBoxOk 2
      ⟨554, 555, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_119 :
    m7bbco_01ab_odBoxOk 2
      ⟨555, 556, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_120 :
    m7bbco_01ab_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_121 :
    m7bbco_01ab_odBoxOk 2
      ⟨557, 558, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_122 :
    m7bbco_01ab_odBoxOk 2
      ⟨558, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_123 :
    m7bbco_01ab_odBoxOk 2
      ⟨559, 560, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_124 :
    m7bbco_01ab_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_125 :
    m7bbco_01ab_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_126 :
    m7bbco_01ab_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_127 :
    m7bbco_01ab_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_128 :
    m7bbco_01ab_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_129 :
    m7bbco_01ab_odBoxOk 2
      ⟨565, 567, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_130 :
    m7bbco_01ab_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_131 :
    m7bbco_01ab_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_132 :
    m7bbco_01ab_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_133 :
    m7bbco_01ab_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_134 :
    m7bbco_01ab_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_135 :
    m7bbco_01ab_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_136 :
    m7bbco_01ab_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_137 :
    m7bbco_01ab_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_138 :
    m7bbco_01ab_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_139 :
    m7bbco_01ab_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_140 :
    m7bbco_01ab_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_141 :
    m7bbco_01ab_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_142 :
    m7bbco_01ab_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_143 :
    m7bbco_01ab_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_144 :
    m7bbco_01ab_odBoxOk 2
      ⟨595, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_145 :
    m7bbco_01ab_odBoxOk 2
      ⟨599, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_146 :
    m7bbco_01ab_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_147 :
    m7bbco_01ab_odBoxOk 2
      ⟨607, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_148 :
    m7bbco_01ab_odBoxOk 2
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_149 :
    m7bbco_01ab_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_150 :
    m7bbco_01ab_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_151 :
    m7bbco_01ab_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_152 :
    m7bbco_01ab_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_153 :
    m7bbco_01ab_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_154 :
    m7bbco_01ab_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_155 :
    m7bbco_01ab_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_156 :
    m7bbco_01ab_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_157 :
    m7bbco_01ab_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_158 :
    m7bbco_01ab_odBoxOk 2
      ⟨651, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_159 :
    m7bbco_01ab_odBoxOk 2
      ⟨655, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_160 :
    m7bbco_01ab_odBoxOk 2
      ⟨659, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_161 :
    m7bbco_01ab_odBoxOk 2
      ⟨663, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_162 :
    m7bbco_01ab_odBoxOk 2
      ⟨667, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_163 :
    m7bbco_01ab_odBoxOk 2
      ⟨671, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_164 :
    m7bbco_01ab_odBoxOk 2
      ⟨675, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_165 :
    m7bbco_01ab_odBoxOk 2
      ⟨683, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_166 :
    m7bbco_01ab_odBoxOk 2
      ⟨691, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_167 :
    m7bbco_01ab_odBoxOk 2
      ⟨699, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_168 :
    m7bbco_01ab_odBoxOk 2
      ⟨707, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_169 :
    m7bbco_01ab_odBoxOk 2
      ⟨715, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_170 :
    m7bbco_01ab_odBoxOk 2
      ⟨723, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_171 :
    m7bbco_01ab_odBoxOk 2
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_172 :
    m7bbco_01ab_odBoxOk 2
      ⟨739, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_173 :
    m7bbco_01ab_odBoxOk 2
      ⟨747, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_174 :
    m7bbco_01ab_odBoxOk 2
      ⟨755, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_175 :
    m7bbco_01ab_odBoxOk 2
      ⟨763, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_176 :
    m7bbco_01ab_odBoxOk 2
      ⟨771, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_177 :
    m7bbco_01ab_odBoxOk 2
      ⟨779, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_178 :
    m7bbco_01ab_odBoxOk 2
      ⟨787, 795, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_179 :
    m7bbco_01ab_odBoxOk 2
      ⟨795, 803, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_180 :
    m7bbco_01ab_odBoxOk 2
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_181 :
    m7bbco_01ab_odBoxOk 2
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_182 :
    m7bbco_01ab_odBoxOk 2
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_183 :
    m7bbco_01ab_odBoxOk 2
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_184 :
    m7bbco_01ab_odBoxOk 2
      ⟨835, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_185 :
    m7bbco_01ab_odBoxOk 2
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_186 :
    m7bbco_01ab_odBoxOk 2
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_187 :
    m7bbco_01ab_odBoxOk 2
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_188 :
    m7bbco_01ab_odBoxOk 2
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_189 :
    m7bbco_01ab_odBoxOk 2
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_190 :
    m7bbco_01ab_odBoxOk 2
      ⟨883, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_191 :
    m7bbco_01ab_odBoxOk 2
      ⟨891, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_192 :
    m7bbco_01ab_odBoxOk 2
      ⟨899, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_193 :
    m7bbco_01ab_odBoxOk 2
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_194 :
    m7bbco_01ab_odBoxOk 2
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_195 :
    m7bbco_01ab_odBoxOk 2
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_196 :
    m7bbco_01ab_odBoxOk 2
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_197 :
    m7bbco_01ab_odBoxOk 2
      ⟨939, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_198 :
    m7bbco_01ab_odBoxOk 2
      ⟨947, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_199 :
    m7bbco_01ab_odBoxOk 2
      ⟨955, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_200 :
    m7bbco_01ab_odBoxOk 2
      ⟨963, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_201 :
    m7bbco_01ab_odBoxOk 2
      ⟨971, 979, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_202 :
    m7bbco_01ab_odBoxOk 2
      ⟨979, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_203 :
    m7bbco_01ab_odBoxOk 2
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_204 :
    m7bbco_01ab_odBoxOk 2
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_205 :
    m7bbco_01ab_odBoxOk 2
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_206 :
    m7bbco_01ab_odBoxOk 2
      ⟨1011, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_207 :
    m7bbco_01ab_odBoxOk 2
      ⟨1019, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_208 :
    m7bbco_01ab_odBoxOk 2
      ⟨1027, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_209 :
    m7bbco_01ab_odBoxOk 2
      ⟨1043, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_210 :
    m7bbco_01ab_odBoxOk 2
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_211 :
    m7bbco_01ab_odBoxOk 2
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_212 :
    m7bbco_01ab_odBoxOk 2
      ⟨1091, 1107, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_213 :
    m7bbco_01ab_odBoxOk 2
      ⟨1107, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_214 :
    m7bbco_01ab_odBoxOk 2
      ⟨1123, 1139, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_215 :
    m7bbco_01ab_odBoxOk 2
      ⟨1139, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_216 :
    m7bbco_01ab_odBoxOk 2
      ⟨1155, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_217 :
    m7bbco_01ab_odBoxOk 2
      ⟨1171, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_218 :
    m7bbco_01ab_odBoxOk 2
      ⟨1187, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_219 :
    m7bbco_01ab_odBoxOk 2
      ⟨1203, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_220 :
    m7bbco_01ab_odBoxOk 2
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_221 :
    m7bbco_01ab_odBoxOk 2
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_222 :
    m7bbco_01ab_odBoxOk 2
      ⟨1251, 1267, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_223 :
    m7bbco_01ab_odBoxOk 2
      ⟨1267, 1299, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_224 :
    m7bbco_01ab_odBoxOk 2
      ⟨1299, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_225 :
    m7bbco_01ab_odBoxOk 2
      ⟨1331, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_226 :
    m7bbco_01ab_odBoxOk 2
      ⟨1363, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_227 :
    m7bbco_01ab_odBoxOk 2
      ⟨1395, 1427, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_228 :
    m7bbco_01ab_odBoxOk 2
      ⟨1427, 1459, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_229 :
    m7bbco_01ab_odBoxOk 2
      ⟨1459, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_230 :
    m7bbco_01ab_odBoxOk 2
      ⟨1491, 1523, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_231 :
    m7bbco_01ab_odBoxOk 2
      ⟨1523, 1555, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_232 :
    m7bbco_01ab_odBoxOk 2
      ⟨1555, 1587, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_233 :
    m7bbco_01ab_odBoxOk 2
      ⟨1587, 1619, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_234 :
    m7bbco_01ab_odBoxOk 2
      ⟨1619, 1651, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_235 :
    m7bbco_01ab_odBoxOk 2
      ⟨1651, 1683, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_236 :
    m7bbco_01ab_odBoxOk 2
      ⟨1683, 1747, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_237 :
    m7bbco_01ab_odBoxOk 2
      ⟨1747, 1811, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_238 :
    m7bbco_01ab_odBoxOk 2
      ⟨1811, 1875, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_239 :
    m7bbco_01ab_odBoxOk 2
      ⟨1875, 1939, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_240 :
    m7bbco_01ab_odBoxOk 2
      ⟨1939, 2003, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_241 :
    m7bbco_01ab_odBoxOk 2
      ⟨2003, 2067, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_242 :
    m7bbco_01ab_odBoxOk 2
      ⟨2067, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_243 :
    m7bbco_01ab_odBoxOk 2
      ⟨2131, 2195, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_244 :
    m7bbco_01ab_odBoxOk 2
      ⟨2195, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_245 :
    m7bbco_01ab_odBoxOk 2
      ⟨2259, 2323, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_246 :
    m7bbco_01ab_odBoxOk 2
      ⟨2323, 2387, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_247 :
    m7bbco_01ab_odBoxOk 2
      ⟨2387, 2515, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_248 :
    m7bbco_01ab_odBoxOk 2
      ⟨2515, 2643, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_249 :
    m7bbco_01ab_odBoxOk 2
      ⟨2643, 2771, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_250 :
    m7bbco_01ab_odBoxOk 2
      ⟨2771, 2899, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_251 :
    m7bbco_01ab_odBoxOk 2
      ⟨2899, 3027, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_252 :
    m7bbco_01ab_odBoxOk 2
      ⟨3027, 3155, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_253 :
    m7bbco_01ab_odBoxOk 2
      ⟨3155, 3283, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_254 :
    m7bbco_01ab_odBoxOk 2
      ⟨3283, 3411, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_255 :
    m7bbco_01ab_odBoxOk 2
      ⟨3411, 3539, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_256 :
    m7bbco_01ab_odBoxOk 2
      ⟨3539, 3667, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_257 :
    m7bbco_01ab_odBoxOk 2
      ⟨3667, 3923, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_258 :
    m7bbco_01ab_odBoxOk 2
      ⟨3923, 4179, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_259 :
    m7bbco_01ab_odBoxOk 2
      ⟨4179, 4435, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_260 :
    m7bbco_01ab_odBoxOk 2
      ⟨4435, 4691, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_261 :
    m7bbco_01ab_odBoxOk 2
      ⟨4691, 4947, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_262 :
    m7bbco_01ab_odBoxOk 2
      ⟨4947, 5203, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_263 :
    m7bbco_01ab_odBoxOk 2
      ⟨5203, 5459, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_264 :
    m7bbco_01ab_odBoxOk 2
      ⟨5459, 5715, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_265 :
    m7bbco_01ab_odBoxOk 2
      ⟨5715, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01ab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      508 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      3 1 (m7bbco_01ab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_59 <|
  hr
private theorem m7bbco_01ab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      556 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      508 128 (m7bbco_01ab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_119 <|
  hr
private theorem m7bbco_01ab_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      803 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      556 128 (m7bbco_01ab_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_179 <|
  hr
private theorem m7bbco_01ab_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      1939 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      803 128 (m7bbco_01ab_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_239 <|
  hr
private theorem m7bbco_01ab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      1939 128 m7bbco_01ab_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01ab_od2_265 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_01ab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01ab_pPos m7bbco_01ab_pNeg m7bbco_01ab_pPosCol m7bbco_01ab_pNegCol
      4114 4120 10860 10875 8000 2
      48 1
      3 1 m7bbco_01ab_od2_boxes = true :=
  m7bbco_01ab_od2_ok_s0 <|
  m7bbco_01ab_od2_ok_s1 <|
  m7bbco_01ab_od2_ok_s2 <|
  m7bbco_01ab_od2_ok_s3 <|
  m7bbco_01ab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
