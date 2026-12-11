/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600baCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.372,1.372625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hr2t6_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00ba_od2_0 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_1 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_2 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_3 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_4 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_5 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_6 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_7 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_8 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_9 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_10 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_11 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_12 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_13 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_14 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_15 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨228, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_16 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨229, 230, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_17 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨230, 231, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_18 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_19 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_20 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_21 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_22 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_23 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_24 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨468, 469, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_25 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨469, 470, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_26 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨470, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_27 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨471, 472, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_28 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_29 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_30 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_31 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_32 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨476, 477, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_33 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨477, 478, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_34 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨478, 479, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_35 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨479, 480, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_36 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨480, 481, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_37 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨481, 482, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_38 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨482, 483, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_39 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨483, 484, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_40 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨484, 485, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_41 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨485, 486, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_42 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_43 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_44 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨488, 489, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_45 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨489, 490, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_46 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨490, 491, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_47 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨491, 492, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_48 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨492, 493, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_49 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_50 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_51 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_52 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_53 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_54 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_55 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_56 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_57 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_58 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_59 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_60 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_61 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_62 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_63 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_64 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_65 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_66 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_67 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_68 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_69 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_70 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_71 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_72 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_73 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_74 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_75 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_76 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_77 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_78 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_79 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_80 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_81 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_82 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_83 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_84 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_85 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨529, 530, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_86 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨530, 531, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_87 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_88 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_89 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_90 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_91 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_92 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_93 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_94 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_95 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_96 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_97 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_98 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_99 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_100 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_101 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_102 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_103 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_104 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_105 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_106 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_107 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_108 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_109 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_110 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_111 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_112 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_113 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨280, 281, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_114 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_115 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨282, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_116 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_117 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨284, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_118 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_119 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_120 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_121 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_122 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_123 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_124 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_125 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_126 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_127 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_128 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_129 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_130 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_131 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_132 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_133 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_134 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_135 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_136 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_137 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_138 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_139 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_140 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_141 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_142 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_143 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_144 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_145 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_146 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_147 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_148 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_149 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_150 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_151 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_152 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_153 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_154 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_155 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_156 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_157 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_158 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_159 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_160 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_161 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_162 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_163 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_164 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_165 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_166 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_167 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_168 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_169 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_170 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_171 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_172 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_173 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_174 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_175 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_176 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_177 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_178 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_179 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_180 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨391, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_181 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_182 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_183 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_184 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_185 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_186 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_187 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_188 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_189 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_190 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_191 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_192 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_193 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_194 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_195 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_196 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_197 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_198 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_199 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_200 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_201 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_202 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨435, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_203 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨437, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_204 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨439, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_205 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨441, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_206 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨443, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_207 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨445, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_208 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨447, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_209 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨449, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_210 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨451, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_211 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨453, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_212 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨455, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_213 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨457, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_214 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_215 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_216 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_217 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_218 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_219 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_220 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_221 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_222 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_223 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨477, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_224 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨479, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_225 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨481, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_226 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨483, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_227 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨487, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_228 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨491, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_229 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨495, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_230 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_231 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_232 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_233 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_234 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_235 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_236 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_237 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_238 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_239 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_240 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨539, 547, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_241 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨547, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_242 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨555, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_243 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_244 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_245 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_246 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_247 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_248 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_249 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_250 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_251 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_252 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_253 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨643, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_254 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨659, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_255 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_256 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨691, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_257 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨707, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_258 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_259 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_260 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_261 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨771, 787, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_262 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨787, 803, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_263 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨803, 819, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_264 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨819, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_265 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨835, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_266 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨867, 899, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_267 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨899, 931, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_268 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨931, 963, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_269 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨963, 995, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_270 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨995, 1027, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_271 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1027, 1059, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_272 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1059, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_273 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_274 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1123, 1155, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_275 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1155, 1219, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_276 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1219, 1283, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_277 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_278 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_279 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_280 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_281 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1539, 1603, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_282 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_283 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_284 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_285 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1795, 1923, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_286 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨1923, 2051, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_287 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_288 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_289 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_290 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_291 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_292 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_293 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨5638, 5891, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_294 :
    m7hr2t6_00ba_odBoxOk 2
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      504 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      3 1 (m7hr2t6_00ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_59 <|
  hr
private theorem m7hr2t6_00ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      287 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      504 128 (m7hr2t6_00ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_119 <|
  hr
private theorem m7hr2t6_00ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      391 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      287 64 (m7hr2t6_00ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_179 <|
  hr
private theorem m7hr2t6_00ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      539 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      391 64 (m7hr2t6_00ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_239 <|
  hr
private theorem m7hr2t6_00ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      539 64 m7hr2t6_00ba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00ba_od2_294 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t6_00ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00ba_pPos m7hr2t6_00ba_pNeg m7hr2t6_00ba_pPosCol m7hr2t6_00ba_pNegCol
      4117 4120 10976 10981 8000 2
      48 1
      3 1 m7hr2t6_00ba_od2_boxes = true :=
  m7hr2t6_00ba_od2_ok_s0 <|
  m7hr2t6_00ba_od2_ok_s1 <|
  m7hr2t6_00ba_od2_ok_s2 <|
  m7hr2t6_00ba_od2_ok_s3 <|
  m7hr2t6_00ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
