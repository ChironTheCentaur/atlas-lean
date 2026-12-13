/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aaa_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bbb_od2_0 :
    m9aaa_07bbb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_1 :
    m9aaa_07bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_2 :
    m9aaa_07bbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_3 :
    m9aaa_07bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_4 :
    m9aaa_07bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_5 :
    m9aaa_07bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_6 :
    m9aaa_07bbb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_7 :
    m9aaa_07bbb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_8 :
    m9aaa_07bbb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_9 :
    m9aaa_07bbb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_10 :
    m9aaa_07bbb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_11 :
    m9aaa_07bbb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_12 :
    m9aaa_07bbb_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_13 :
    m9aaa_07bbb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_14 :
    m9aaa_07bbb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_15 :
    m9aaa_07bbb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_16 :
    m9aaa_07bbb_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_17 :
    m9aaa_07bbb_odBoxOk 2
      ⟨233, 234, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_18 :
    m9aaa_07bbb_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_19 :
    m9aaa_07bbb_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_20 :
    m9aaa_07bbb_odBoxOk 2
      ⟨470, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_21 :
    m9aaa_07bbb_odBoxOk 2
      ⟨471, 472, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_22 :
    m9aaa_07bbb_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_23 :
    m9aaa_07bbb_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_24 :
    m9aaa_07bbb_odBoxOk 2
      ⟨474, 475, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_25 :
    m9aaa_07bbb_odBoxOk 2
      ⟨475, 476, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_26 :
    m9aaa_07bbb_odBoxOk 2
      ⟨476, 477, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_27 :
    m9aaa_07bbb_odBoxOk 2
      ⟨477, 478, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_28 :
    m9aaa_07bbb_odBoxOk 2
      ⟨478, 479, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_29 :
    m9aaa_07bbb_odBoxOk 2
      ⟨479, 480, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_30 :
    m9aaa_07bbb_odBoxOk 2
      ⟨480, 481, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_31 :
    m9aaa_07bbb_odBoxOk 2
      ⟨481, 482, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_32 :
    m9aaa_07bbb_odBoxOk 2
      ⟨482, 483, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_33 :
    m9aaa_07bbb_odBoxOk 2
      ⟨483, 484, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_34 :
    m9aaa_07bbb_odBoxOk 2
      ⟨484, 485, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_35 :
    m9aaa_07bbb_odBoxOk 2
      ⟨485, 486, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_36 :
    m9aaa_07bbb_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_37 :
    m9aaa_07bbb_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_38 :
    m9aaa_07bbb_odBoxOk 2
      ⟨488, 489, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_39 :
    m9aaa_07bbb_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_40 :
    m9aaa_07bbb_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_41 :
    m9aaa_07bbb_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_42 :
    m9aaa_07bbb_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_43 :
    m9aaa_07bbb_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_44 :
    m9aaa_07bbb_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_45 :
    m9aaa_07bbb_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_46 :
    m9aaa_07bbb_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_47 :
    m9aaa_07bbb_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_48 :
    m9aaa_07bbb_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_49 :
    m9aaa_07bbb_odBoxOk 2
      ⟨499, 501, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_50 :
    m9aaa_07bbb_odBoxOk 2
      ⟨501, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_51 :
    m9aaa_07bbb_odBoxOk 2
      ⟨503, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_52 :
    m9aaa_07bbb_odBoxOk 2
      ⟨505, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_53 :
    m9aaa_07bbb_odBoxOk 2
      ⟨507, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_54 :
    m9aaa_07bbb_odBoxOk 2
      ⟨509, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_55 :
    m9aaa_07bbb_odBoxOk 2
      ⟨511, 513, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_56 :
    m9aaa_07bbb_odBoxOk 2
      ⟨513, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_57 :
    m9aaa_07bbb_odBoxOk 2
      ⟨515, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_58 :
    m9aaa_07bbb_odBoxOk 2
      ⟨517, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_59 :
    m9aaa_07bbb_odBoxOk 2
      ⟨519, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_60 :
    m9aaa_07bbb_odBoxOk 2
      ⟨521, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_61 :
    m9aaa_07bbb_odBoxOk 2
      ⟨523, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_62 :
    m9aaa_07bbb_odBoxOk 2
      ⟨525, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_63 :
    m9aaa_07bbb_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_64 :
    m9aaa_07bbb_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_65 :
    m9aaa_07bbb_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_66 :
    m9aaa_07bbb_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_67 :
    m9aaa_07bbb_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_68 :
    m9aaa_07bbb_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_69 :
    m9aaa_07bbb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_70 :
    m9aaa_07bbb_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_71 :
    m9aaa_07bbb_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_72 :
    m9aaa_07bbb_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_73 :
    m9aaa_07bbb_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_74 :
    m9aaa_07bbb_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_75 :
    m9aaa_07bbb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_76 :
    m9aaa_07bbb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_77 :
    m9aaa_07bbb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_78 :
    m9aaa_07bbb_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_79 :
    m9aaa_07bbb_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_80 :
    m9aaa_07bbb_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_81 :
    m9aaa_07bbb_odBoxOk 2
      ⟨547, 548, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_82 :
    m9aaa_07bbb_odBoxOk 2
      ⟨548, 549, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_83 :
    m9aaa_07bbb_odBoxOk 2
      ⟨549, 550, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_84 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1100, 1101, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_85 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1101, 1102, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_86 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1102, 1103, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_87 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1103, 1104, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_88 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1104, 1105, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_89 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1105, 1106, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_90 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1106, 1107, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_91 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1107, 1108, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_92 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1108, 1109, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_93 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1109, 1110, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_94 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1110, 1111, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_95 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1111, 1112, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_96 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1112, 1113, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_97 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1113, 1114, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_98 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1114, 1115, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_99 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1115, 1116, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_100 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1116, 1117, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_101 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1117, 1118, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_102 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1118, 1119, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_103 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1119, 1120, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_104 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1120, 1121, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_105 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1121, 1122, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_106 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1122, 1123, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_107 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1123, 1124, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_108 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1124, 1125, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_109 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1125, 1127, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_110 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1127, 1129, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_111 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1129, 1131, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_112 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1131, 1133, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_113 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1133, 1135, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_114 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1135, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_115 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1137, 1139, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_116 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1139, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_117 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1141, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_118 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1143, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_119 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1145, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_120 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1147, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_121 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1149, 1153, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_122 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1153, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_123 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1157, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_124 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1161, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_125 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1165, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_126 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1169, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_127 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1173, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_128 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1177, 1181, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_129 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1181, 1185, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_130 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1185, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_131 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1189, 1193, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_132 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1193, 1197, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_133 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1197, 1201, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_134 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1201, 1205, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_135 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1205, 1209, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_136 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1209, 1217, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_137 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1217, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_138 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1225, 1233, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_139 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1233, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_140 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1241, 1249, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_141 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1249, 1257, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_142 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1257, 1265, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_143 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1265, 1273, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_144 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1273, 1281, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_145 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1281, 1289, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_146 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1289, 1297, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_147 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1297, 1305, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_148 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1305, 1313, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_149 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1313, 1321, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_150 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1321, 1329, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_151 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1329, 1337, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_152 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1337, 1345, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_153 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1345, 1353, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_154 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1353, 1361, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_155 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1361, 1369, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_156 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1369, 1377, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_157 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1377, 1385, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_158 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1385, 1393, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_159 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1393, 1401, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_160 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1401, 1409, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_161 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1409, 1417, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_162 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1417, 1433, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_163 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1433, 1449, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_164 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1449, 1465, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_165 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1465, 1481, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_166 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1481, 1497, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_167 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1497, 1513, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_168 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1513, 1529, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_169 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1529, 1545, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_170 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1545, 1561, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_171 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1561, 1577, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_172 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1577, 1593, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_173 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1593, 1609, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_174 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1609, 1625, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_175 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1625, 1641, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_176 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1641, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_177 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1657, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_178 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1673, 1689, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_179 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1689, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_180 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1705, 1721, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_181 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1721, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_182 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1737, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_183 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1753, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_184 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1769, 1785, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_185 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1785, 1801, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_186 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1801, 1817, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_187 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1817, 1833, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_188 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1833, 1849, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_189 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1849, 1865, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_190 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1865, 1881, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_191 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1881, 1897, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_192 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1897, 1913, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_193 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1913, 1929, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_194 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1929, 1945, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_195 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1945, 1961, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_196 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1961, 1977, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_197 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1977, 1993, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_198 :
    m9aaa_07bbb_odBoxOk 2
      ⟨1993, 2009, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_199 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2009, 2025, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_200 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2025, 2041, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_201 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2041, 2057, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_202 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2057, 2073, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_203 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2073, 2089, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_204 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2089, 2105, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_205 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2105, 2137, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_206 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2137, 2169, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_207 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2169, 2201, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_208 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2201, 2233, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_209 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2233, 2265, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_210 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2265, 2297, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_211 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2297, 2329, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_212 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2329, 2361, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_213 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2361, 2393, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_214 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2393, 2425, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_215 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2425, 2457, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_216 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2457, 2489, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_217 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2489, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_218 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2521, 2553, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_219 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2553, 2585, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_220 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2585, 2617, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_221 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2617, 2649, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_222 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2649, 2681, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_223 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2681, 2713, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_224 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2713, 2745, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_225 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2745, 2809, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_226 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2809, 2873, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_227 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2873, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_228 :
    m9aaa_07bbb_odBoxOk 2
      ⟨2937, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_229 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3001, 3065, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_230 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3065, 3129, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_231 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3129, 3193, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_232 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3193, 3257, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_233 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3257, 3321, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_234 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3321, 3385, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_235 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3385, 3449, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_236 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3449, 3513, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_237 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3513, 3577, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_238 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3577, 3641, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_239 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3641, 3705, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_240 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3705, 3769, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_241 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3769, 3833, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_242 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3833, 3897, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_243 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3897, 3961, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_244 :
    m9aaa_07bbb_odBoxOk 2
      ⟨3961, 4089, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_245 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4089, 4217, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_246 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4217, 4345, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_247 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4345, 4473, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_248 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4473, 4601, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_249 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4601, 4729, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_250 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4729, 4857, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_251 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4857, 4985, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_252 :
    m9aaa_07bbb_odBoxOk 2
      ⟨4985, 5113, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_253 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5113, 5241, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_254 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5241, 5369, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_255 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5369, 5497, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_256 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5497, 5625, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_257 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5625, 5753, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_258 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5753, 5881, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_259 :
    m9aaa_07bbb_odBoxOk 2
      ⟨5881, 6009, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_260 :
    m9aaa_07bbb_odBoxOk 2
      ⟨6009, 6137, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_261 :
    m9aaa_07bbb_odBoxOk 2
      ⟨6137, 6393, 256, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_262 :
    m9aaa_07bbb_odBoxOk 2
      ⟨6393, 6649, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_263 :
    m9aaa_07bbb_odBoxOk 2
      ⟨6649, 6905, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_264 :
    m9aaa_07bbb_odBoxOk 2
      ⟨6905, 7161, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_265 :
    m9aaa_07bbb_odBoxOk 2
      ⟨7161, 7417, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_266 :
    m9aaa_07bbb_odBoxOk 2
      ⟨7417, 7673, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_267 :
    m9aaa_07bbb_odBoxOk 2
      ⟨7673, 7929, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_268 :
    m9aaa_07bbb_odBoxOk 2
      ⟨7929, 8185, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_269 :
    m9aaa_07bbb_odBoxOk 2
      ⟨8185, 8441, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_270 :
    m9aaa_07bbb_odBoxOk 2
      ⟨8441, 8697, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_271 :
    m9aaa_07bbb_odBoxOk 2
      ⟨8697, 8953, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_272 :
    m9aaa_07bbb_odBoxOk 2
      ⟨8953, 9209, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_273 :
    m9aaa_07bbb_odBoxOk 2
      ⟨9209, 9465, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_274 :
    m9aaa_07bbb_odBoxOk 2
      ⟨9465, 9721, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_275 :
    m9aaa_07bbb_odBoxOk 2
      ⟨9721, 9977, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_276 :
    m9aaa_07bbb_odBoxOk 2
      ⟨9977, 10233, 256, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_277 :
    m9aaa_07bbb_odBoxOk 2
      ⟨10233, 10489, 256, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_278 :
    m9aaa_07bbb_odBoxOk 2
      ⟨10489, 11001, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_279 :
    m9aaa_07bbb_odBoxOk 2
      ⟨11001, 11513, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_280 :
    m9aaa_07bbb_odBoxOk 2
      ⟨23026, 23801, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_281 :
    m9aaa_07bbb_odBoxOk 2
      ⟨23801, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      521 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      3 1 (m9aaa_07bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_59 <|
  hr
private theorem m9aaa_07bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      1147 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      521 128 (m9aaa_07bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_119 <|
  hr
private theorem m9aaa_07bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      1705 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      1147 256 (m9aaa_07bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_179 <|
  hr
private theorem m9aaa_07bbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      3705 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      1705 256 (m9aaa_07bbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_239 <|
  hr
private theorem m9aaa_07bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      3705 256 m9aaa_07bbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od2_281 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 2
      48 1
      3 1 m9aaa_07bbb_od2_boxes = true :=
  m9aaa_07bbb_od2_ok_s0 <|
  m9aaa_07bbb_od2_ok_s1 <|
  m9aaa_07bbb_od2_ok_s2 <|
  m9aaa_07bbb_od2_ok_s3 <|
  m9aaa_07bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
