/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopMid00bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.517131,0.517175]x[1.399063,1.399125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6tm_00bbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tm_00bbb_od2_0 :
    b6tm_00bbb_odBoxOk 2
      ⟨48, 49, 16, 57, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1 :
    b6tm_00bbb_odBoxOk 2
      ⟨49, 50, 16, 57, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_2 :
    b6tm_00bbb_odBoxOk 2
      ⟨100, 101, 32, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_3 :
    b6tm_00bbb_odBoxOk 2
      ⟨101, 102, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_4 :
    b6tm_00bbb_odBoxOk 2
      ⟨102, 103, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_5 :
    b6tm_00bbb_odBoxOk 2
      ⟨103, 104, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_6 :
    b6tm_00bbb_odBoxOk 2
      ⟨104, 105, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_7 :
    b6tm_00bbb_odBoxOk 2
      ⟨105, 106, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_8 :
    b6tm_00bbb_odBoxOk 2
      ⟨106, 107, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_9 :
    b6tm_00bbb_odBoxOk 2
      ⟨107, 108, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_10 :
    b6tm_00bbb_odBoxOk 2
      ⟨108, 109, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_11 :
    b6tm_00bbb_odBoxOk 2
      ⟨109, 110, 32, 57, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_12 :
    b6tm_00bbb_odBoxOk 2
      ⟨110, 111, 32, 57, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_13 :
    b6tm_00bbb_odBoxOk 2
      ⟨111, 112, 32, 57, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_14 :
    b6tm_00bbb_odBoxOk 2
      ⟨224, 225, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_15 :
    b6tm_00bbb_odBoxOk 2
      ⟨225, 226, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_16 :
    b6tm_00bbb_odBoxOk 2
      ⟨226, 227, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_17 :
    b6tm_00bbb_odBoxOk 2
      ⟨227, 228, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_18 :
    b6tm_00bbb_odBoxOk 2
      ⟨228, 229, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_19 :
    b6tm_00bbb_odBoxOk 2
      ⟨229, 230, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_20 :
    b6tm_00bbb_odBoxOk 2
      ⟨230, 231, 64, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_21 :
    b6tm_00bbb_odBoxOk 2
      ⟨231, 232, 64, 57, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_22 :
    b6tm_00bbb_odBoxOk 2
      ⟨464, 465, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_23 :
    b6tm_00bbb_odBoxOk 2
      ⟨465, 466, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_24 :
    b6tm_00bbb_odBoxOk 2
      ⟨466, 467, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_25 :
    b6tm_00bbb_odBoxOk 2
      ⟨467, 468, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_26 :
    b6tm_00bbb_odBoxOk 2
      ⟨468, 469, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_27 :
    b6tm_00bbb_odBoxOk 2
      ⟨469, 470, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_28 :
    b6tm_00bbb_odBoxOk 2
      ⟨470, 471, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_29 :
    b6tm_00bbb_odBoxOk 2
      ⟨471, 472, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_30 :
    b6tm_00bbb_odBoxOk 2
      ⟨472, 473, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_31 :
    b6tm_00bbb_odBoxOk 2
      ⟨473, 474, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_32 :
    b6tm_00bbb_odBoxOk 2
      ⟨474, 475, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_33 :
    b6tm_00bbb_odBoxOk 2
      ⟨475, 476, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_34 :
    b6tm_00bbb_odBoxOk 2
      ⟨476, 477, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_35 :
    b6tm_00bbb_odBoxOk 2
      ⟨477, 478, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_36 :
    b6tm_00bbb_odBoxOk 2
      ⟨478, 479, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_37 :
    b6tm_00bbb_odBoxOk 2
      ⟨479, 480, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_38 :
    b6tm_00bbb_odBoxOk 2
      ⟨480, 481, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_39 :
    b6tm_00bbb_odBoxOk 2
      ⟨481, 482, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_40 :
    b6tm_00bbb_odBoxOk 2
      ⟨482, 483, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_41 :
    b6tm_00bbb_odBoxOk 2
      ⟨483, 484, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_42 :
    b6tm_00bbb_odBoxOk 2
      ⟨484, 485, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_43 :
    b6tm_00bbb_odBoxOk 2
      ⟨485, 486, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_44 :
    b6tm_00bbb_odBoxOk 2
      ⟨486, 487, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_45 :
    b6tm_00bbb_odBoxOk 2
      ⟨487, 488, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_46 :
    b6tm_00bbb_odBoxOk 2
      ⟨488, 489, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_47 :
    b6tm_00bbb_odBoxOk 2
      ⟨489, 490, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_48 :
    b6tm_00bbb_odBoxOk 2
      ⟨490, 491, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_49 :
    b6tm_00bbb_odBoxOk 2
      ⟨491, 492, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_50 :
    b6tm_00bbb_odBoxOk 2
      ⟨492, 493, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_51 :
    b6tm_00bbb_odBoxOk 2
      ⟨493, 494, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_52 :
    b6tm_00bbb_odBoxOk 2
      ⟨494, 495, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_53 :
    b6tm_00bbb_odBoxOk 2
      ⟨495, 496, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_54 :
    b6tm_00bbb_odBoxOk 2
      ⟨496, 497, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_55 :
    b6tm_00bbb_odBoxOk 2
      ⟨497, 498, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_56 :
    b6tm_00bbb_odBoxOk 2
      ⟨498, 499, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_57 :
    b6tm_00bbb_odBoxOk 2
      ⟨499, 500, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_58 :
    b6tm_00bbb_odBoxOk 2
      ⟨500, 501, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_59 :
    b6tm_00bbb_odBoxOk 2
      ⟨501, 502, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_60 :
    b6tm_00bbb_odBoxOk 2
      ⟨502, 503, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_61 :
    b6tm_00bbb_odBoxOk 2
      ⟨503, 504, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_62 :
    b6tm_00bbb_odBoxOk 2
      ⟨504, 505, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_63 :
    b6tm_00bbb_odBoxOk 2
      ⟨505, 506, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_64 :
    b6tm_00bbb_odBoxOk 2
      ⟨506, 507, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_65 :
    b6tm_00bbb_odBoxOk 2
      ⟨507, 508, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_66 :
    b6tm_00bbb_odBoxOk 2
      ⟨508, 509, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_67 :
    b6tm_00bbb_odBoxOk 2
      ⟨509, 510, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_68 :
    b6tm_00bbb_odBoxOk 2
      ⟨510, 511, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_69 :
    b6tm_00bbb_odBoxOk 2
      ⟨511, 512, 128, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_70 :
    b6tm_00bbb_odBoxOk 2
      ⟨512, 513, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_71 :
    b6tm_00bbb_odBoxOk 2
      ⟨513, 514, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_72 :
    b6tm_00bbb_odBoxOk 2
      ⟨514, 515, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_73 :
    b6tm_00bbb_odBoxOk 2
      ⟨515, 516, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_74 :
    b6tm_00bbb_odBoxOk 2
      ⟨516, 517, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_75 :
    b6tm_00bbb_odBoxOk 2
      ⟨517, 518, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_76 :
    b6tm_00bbb_odBoxOk 2
      ⟨518, 519, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_77 :
    b6tm_00bbb_odBoxOk 2
      ⟨519, 520, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_78 :
    b6tm_00bbb_odBoxOk 2
      ⟨520, 521, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_79 :
    b6tm_00bbb_odBoxOk 2
      ⟨521, 522, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_80 :
    b6tm_00bbb_odBoxOk 2
      ⟨522, 523, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_81 :
    b6tm_00bbb_odBoxOk 2
      ⟨523, 524, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_82 :
    b6tm_00bbb_odBoxOk 2
      ⟨524, 525, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_83 :
    b6tm_00bbb_odBoxOk 2
      ⟨525, 526, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_84 :
    b6tm_00bbb_odBoxOk 2
      ⟨526, 527, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_85 :
    b6tm_00bbb_odBoxOk 2
      ⟨527, 528, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_86 :
    b6tm_00bbb_odBoxOk 2
      ⟨528, 529, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_87 :
    b6tm_00bbb_odBoxOk 2
      ⟨529, 530, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_88 :
    b6tm_00bbb_odBoxOk 2
      ⟨530, 531, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_89 :
    b6tm_00bbb_odBoxOk 2
      ⟨531, 532, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_90 :
    b6tm_00bbb_odBoxOk 2
      ⟨532, 533, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_91 :
    b6tm_00bbb_odBoxOk 2
      ⟨533, 534, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_92 :
    b6tm_00bbb_odBoxOk 2
      ⟨534, 535, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_93 :
    b6tm_00bbb_odBoxOk 2
      ⟨535, 536, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_94 :
    b6tm_00bbb_odBoxOk 2
      ⟨536, 537, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_95 :
    b6tm_00bbb_odBoxOk 2
      ⟨537, 538, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_96 :
    b6tm_00bbb_odBoxOk 2
      ⟨538, 539, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_97 :
    b6tm_00bbb_odBoxOk 2
      ⟨539, 540, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_98 :
    b6tm_00bbb_odBoxOk 2
      ⟨540, 541, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_99 :
    b6tm_00bbb_odBoxOk 2
      ⟨541, 542, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_100 :
    b6tm_00bbb_odBoxOk 2
      ⟨542, 543, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_101 :
    b6tm_00bbb_odBoxOk 2
      ⟨543, 544, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_102 :
    b6tm_00bbb_odBoxOk 2
      ⟨544, 545, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_103 :
    b6tm_00bbb_odBoxOk 2
      ⟨545, 546, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_104 :
    b6tm_00bbb_odBoxOk 2
      ⟨546, 547, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_105 :
    b6tm_00bbb_odBoxOk 2
      ⟨547, 548, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_106 :
    b6tm_00bbb_odBoxOk 2
      ⟨548, 549, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_107 :
    b6tm_00bbb_odBoxOk 2
      ⟨549, 550, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_108 :
    b6tm_00bbb_odBoxOk 2
      ⟨550, 551, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_109 :
    b6tm_00bbb_odBoxOk 2
      ⟨551, 552, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_110 :
    b6tm_00bbb_odBoxOk 2
      ⟨552, 553, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_111 :
    b6tm_00bbb_odBoxOk 2
      ⟨553, 554, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_112 :
    b6tm_00bbb_odBoxOk 2
      ⟨554, 555, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_113 :
    b6tm_00bbb_odBoxOk 2
      ⟨555, 556, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_114 :
    b6tm_00bbb_odBoxOk 2
      ⟨556, 557, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_115 :
    b6tm_00bbb_odBoxOk 2
      ⟨557, 558, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_116 :
    b6tm_00bbb_odBoxOk 2
      ⟨558, 559, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_117 :
    b6tm_00bbb_odBoxOk 2
      ⟨559, 560, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_118 :
    b6tm_00bbb_odBoxOk 2
      ⟨560, 561, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_119 :
    b6tm_00bbb_odBoxOk 2
      ⟨561, 562, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_120 :
    b6tm_00bbb_odBoxOk 2
      ⟨562, 563, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_121 :
    b6tm_00bbb_odBoxOk 2
      ⟨563, 564, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_122 :
    b6tm_00bbb_odBoxOk 2
      ⟨564, 565, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_123 :
    b6tm_00bbb_odBoxOk 2
      ⟨565, 566, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_124 :
    b6tm_00bbb_odBoxOk 2
      ⟨566, 567, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_125 :
    b6tm_00bbb_odBoxOk 2
      ⟨567, 568, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_126 :
    b6tm_00bbb_odBoxOk 2
      ⟨568, 569, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_127 :
    b6tm_00bbb_odBoxOk 2
      ⟨569, 570, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_128 :
    b6tm_00bbb_odBoxOk 2
      ⟨570, 571, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_129 :
    b6tm_00bbb_odBoxOk 2
      ⟨571, 572, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_130 :
    b6tm_00bbb_odBoxOk 2
      ⟨572, 573, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_131 :
    b6tm_00bbb_odBoxOk 2
      ⟨573, 574, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_132 :
    b6tm_00bbb_odBoxOk 2
      ⟨574, 575, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_133 :
    b6tm_00bbb_odBoxOk 2
      ⟨575, 576, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_134 :
    b6tm_00bbb_odBoxOk 2
      ⟨576, 577, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_135 :
    b6tm_00bbb_odBoxOk 2
      ⟨577, 578, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_136 :
    b6tm_00bbb_odBoxOk 2
      ⟨578, 579, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_137 :
    b6tm_00bbb_odBoxOk 2
      ⟨579, 580, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_138 :
    b6tm_00bbb_odBoxOk 2
      ⟨580, 581, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_139 :
    b6tm_00bbb_odBoxOk 2
      ⟨581, 582, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_140 :
    b6tm_00bbb_odBoxOk 2
      ⟨582, 583, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_141 :
    b6tm_00bbb_odBoxOk 2
      ⟨583, 584, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_142 :
    b6tm_00bbb_odBoxOk 2
      ⟨584, 585, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_143 :
    b6tm_00bbb_odBoxOk 2
      ⟨585, 586, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_144 :
    b6tm_00bbb_odBoxOk 2
      ⟨586, 587, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_145 :
    b6tm_00bbb_odBoxOk 2
      ⟨587, 588, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_146 :
    b6tm_00bbb_odBoxOk 2
      ⟨588, 589, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_147 :
    b6tm_00bbb_odBoxOk 2
      ⟨589, 590, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_148 :
    b6tm_00bbb_odBoxOk 2
      ⟨590, 591, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_149 :
    b6tm_00bbb_odBoxOk 2
      ⟨591, 592, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_150 :
    b6tm_00bbb_odBoxOk 2
      ⟨592, 593, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_151 :
    b6tm_00bbb_odBoxOk 2
      ⟨593, 594, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_152 :
    b6tm_00bbb_odBoxOk 2
      ⟨594, 595, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_153 :
    b6tm_00bbb_odBoxOk 2
      ⟨595, 596, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_154 :
    b6tm_00bbb_odBoxOk 2
      ⟨596, 597, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_155 :
    b6tm_00bbb_odBoxOk 2
      ⟨597, 598, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_156 :
    b6tm_00bbb_odBoxOk 2
      ⟨598, 599, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_157 :
    b6tm_00bbb_odBoxOk 2
      ⟨599, 600, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_158 :
    b6tm_00bbb_odBoxOk 2
      ⟨600, 601, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_159 :
    b6tm_00bbb_odBoxOk 2
      ⟨601, 602, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_160 :
    b6tm_00bbb_odBoxOk 2
      ⟨602, 603, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_161 :
    b6tm_00bbb_odBoxOk 2
      ⟨603, 604, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_162 :
    b6tm_00bbb_odBoxOk 2
      ⟨604, 605, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_163 :
    b6tm_00bbb_odBoxOk 2
      ⟨605, 606, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_164 :
    b6tm_00bbb_odBoxOk 2
      ⟨606, 607, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_165 :
    b6tm_00bbb_odBoxOk 2
      ⟨607, 608, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_166 :
    b6tm_00bbb_odBoxOk 2
      ⟨608, 609, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_167 :
    b6tm_00bbb_odBoxOk 2
      ⟨609, 610, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_168 :
    b6tm_00bbb_odBoxOk 2
      ⟨610, 611, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_169 :
    b6tm_00bbb_odBoxOk 2
      ⟨611, 612, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_170 :
    b6tm_00bbb_odBoxOk 2
      ⟨612, 613, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_171 :
    b6tm_00bbb_odBoxOk 2
      ⟨613, 614, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_172 :
    b6tm_00bbb_odBoxOk 2
      ⟨614, 615, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_173 :
    b6tm_00bbb_odBoxOk 2
      ⟨615, 616, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_174 :
    b6tm_00bbb_odBoxOk 2
      ⟨616, 617, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_175 :
    b6tm_00bbb_odBoxOk 2
      ⟨617, 618, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_176 :
    b6tm_00bbb_odBoxOk 2
      ⟨618, 619, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_177 :
    b6tm_00bbb_odBoxOk 2
      ⟨619, 620, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_178 :
    b6tm_00bbb_odBoxOk 2
      ⟨620, 621, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_179 :
    b6tm_00bbb_odBoxOk 2
      ⟨621, 622, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_180 :
    b6tm_00bbb_odBoxOk 2
      ⟨622, 623, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_181 :
    b6tm_00bbb_odBoxOk 2
      ⟨623, 624, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_182 :
    b6tm_00bbb_odBoxOk 2
      ⟨624, 625, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_183 :
    b6tm_00bbb_odBoxOk 2
      ⟨625, 626, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_184 :
    b6tm_00bbb_odBoxOk 2
      ⟨626, 627, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_185 :
    b6tm_00bbb_odBoxOk 2
      ⟨627, 628, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_186 :
    b6tm_00bbb_odBoxOk 2
      ⟨628, 629, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_187 :
    b6tm_00bbb_odBoxOk 2
      ⟨629, 630, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_188 :
    b6tm_00bbb_odBoxOk 2
      ⟨630, 631, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_189 :
    b6tm_00bbb_odBoxOk 2
      ⟨631, 632, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_190 :
    b6tm_00bbb_odBoxOk 2
      ⟨632, 633, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_191 :
    b6tm_00bbb_odBoxOk 2
      ⟨633, 634, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_192 :
    b6tm_00bbb_odBoxOk 2
      ⟨634, 635, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_193 :
    b6tm_00bbb_odBoxOk 2
      ⟨635, 636, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_194 :
    b6tm_00bbb_odBoxOk 2
      ⟨636, 637, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_195 :
    b6tm_00bbb_odBoxOk 2
      ⟨637, 638, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_196 :
    b6tm_00bbb_odBoxOk 2
      ⟨638, 639, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_197 :
    b6tm_00bbb_odBoxOk 2
      ⟨639, 640, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_198 :
    b6tm_00bbb_odBoxOk 2
      ⟨640, 641, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_199 :
    b6tm_00bbb_odBoxOk 2
      ⟨641, 642, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_200 :
    b6tm_00bbb_odBoxOk 2
      ⟨642, 643, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_201 :
    b6tm_00bbb_odBoxOk 2
      ⟨643, 644, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_202 :
    b6tm_00bbb_odBoxOk 2
      ⟨644, 645, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_203 :
    b6tm_00bbb_odBoxOk 2
      ⟨645, 646, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_204 :
    b6tm_00bbb_odBoxOk 2
      ⟨646, 647, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_205 :
    b6tm_00bbb_odBoxOk 2
      ⟨647, 648, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_206 :
    b6tm_00bbb_odBoxOk 2
      ⟨648, 649, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_207 :
    b6tm_00bbb_odBoxOk 2
      ⟨649, 650, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_208 :
    b6tm_00bbb_odBoxOk 2
      ⟨650, 651, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_209 :
    b6tm_00bbb_odBoxOk 2
      ⟨651, 652, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_210 :
    b6tm_00bbb_odBoxOk 2
      ⟨652, 653, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_211 :
    b6tm_00bbb_odBoxOk 2
      ⟨653, 654, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_212 :
    b6tm_00bbb_odBoxOk 2
      ⟨654, 655, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_213 :
    b6tm_00bbb_odBoxOk 2
      ⟨655, 656, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_214 :
    b6tm_00bbb_odBoxOk 2
      ⟨656, 657, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_215 :
    b6tm_00bbb_odBoxOk 2
      ⟨657, 658, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_216 :
    b6tm_00bbb_odBoxOk 2
      ⟨658, 659, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_217 :
    b6tm_00bbb_odBoxOk 2
      ⟨659, 660, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_218 :
    b6tm_00bbb_odBoxOk 2
      ⟨660, 661, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_219 :
    b6tm_00bbb_odBoxOk 2
      ⟨661, 662, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_220 :
    b6tm_00bbb_odBoxOk 2
      ⟨662, 663, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_221 :
    b6tm_00bbb_odBoxOk 2
      ⟨663, 664, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_222 :
    b6tm_00bbb_odBoxOk 2
      ⟨664, 665, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_223 :
    b6tm_00bbb_odBoxOk 2
      ⟨665, 666, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_224 :
    b6tm_00bbb_odBoxOk 2
      ⟨666, 667, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_225 :
    b6tm_00bbb_odBoxOk 2
      ⟨667, 668, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_226 :
    b6tm_00bbb_odBoxOk 2
      ⟨668, 669, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_227 :
    b6tm_00bbb_odBoxOk 2
      ⟨669, 670, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_228 :
    b6tm_00bbb_odBoxOk 2
      ⟨670, 671, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_229 :
    b6tm_00bbb_odBoxOk 2
      ⟨671, 672, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_230 :
    b6tm_00bbb_odBoxOk 2
      ⟨672, 673, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_231 :
    b6tm_00bbb_odBoxOk 2
      ⟨673, 674, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_232 :
    b6tm_00bbb_odBoxOk 2
      ⟨674, 675, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_233 :
    b6tm_00bbb_odBoxOk 2
      ⟨675, 676, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_234 :
    b6tm_00bbb_odBoxOk 2
      ⟨676, 677, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_235 :
    b6tm_00bbb_odBoxOk 2
      ⟨677, 678, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_236 :
    b6tm_00bbb_odBoxOk 2
      ⟨678, 679, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_237 :
    b6tm_00bbb_odBoxOk 2
      ⟨679, 680, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_238 :
    b6tm_00bbb_odBoxOk 2
      ⟨680, 681, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_239 :
    b6tm_00bbb_odBoxOk 2
      ⟨681, 682, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_240 :
    b6tm_00bbb_odBoxOk 2
      ⟨682, 683, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_241 :
    b6tm_00bbb_odBoxOk 2
      ⟨683, 684, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_242 :
    b6tm_00bbb_odBoxOk 2
      ⟨684, 685, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_243 :
    b6tm_00bbb_odBoxOk 2
      ⟨685, 686, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_244 :
    b6tm_00bbb_odBoxOk 2
      ⟨686, 687, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_245 :
    b6tm_00bbb_odBoxOk 2
      ⟨687, 688, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_246 :
    b6tm_00bbb_odBoxOk 2
      ⟨688, 689, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_247 :
    b6tm_00bbb_odBoxOk 2
      ⟨689, 690, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_248 :
    b6tm_00bbb_odBoxOk 2
      ⟨690, 691, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_249 :
    b6tm_00bbb_odBoxOk 2
      ⟨691, 692, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_250 :
    b6tm_00bbb_odBoxOk 2
      ⟨692, 693, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_251 :
    b6tm_00bbb_odBoxOk 2
      ⟨693, 694, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_252 :
    b6tm_00bbb_odBoxOk 2
      ⟨694, 695, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_253 :
    b6tm_00bbb_odBoxOk 2
      ⟨695, 696, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_254 :
    b6tm_00bbb_odBoxOk 2
      ⟨696, 697, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_255 :
    b6tm_00bbb_odBoxOk 2
      ⟨697, 699, 128, 55, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_256 :
    b6tm_00bbb_odBoxOk 2
      ⟨699, 701, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_257 :
    b6tm_00bbb_odBoxOk 2
      ⟨701, 703, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_258 :
    b6tm_00bbb_odBoxOk 2
      ⟨703, 705, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_259 :
    b6tm_00bbb_odBoxOk 2
      ⟨705, 707, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_260 :
    b6tm_00bbb_odBoxOk 2
      ⟨707, 709, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_261 :
    b6tm_00bbb_odBoxOk 2
      ⟨709, 711, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_262 :
    b6tm_00bbb_odBoxOk 2
      ⟨711, 713, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_263 :
    b6tm_00bbb_odBoxOk 2
      ⟨713, 715, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_264 :
    b6tm_00bbb_odBoxOk 2
      ⟨715, 717, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_265 :
    b6tm_00bbb_odBoxOk 2
      ⟨717, 719, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_266 :
    b6tm_00bbb_odBoxOk 2
      ⟨719, 721, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_267 :
    b6tm_00bbb_odBoxOk 2
      ⟨721, 723, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_268 :
    b6tm_00bbb_odBoxOk 2
      ⟨723, 725, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_269 :
    b6tm_00bbb_odBoxOk 2
      ⟨725, 727, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_270 :
    b6tm_00bbb_odBoxOk 2
      ⟨727, 729, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_271 :
    b6tm_00bbb_odBoxOk 2
      ⟨729, 731, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_272 :
    b6tm_00bbb_odBoxOk 2
      ⟨731, 733, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_273 :
    b6tm_00bbb_odBoxOk 2
      ⟨733, 735, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_274 :
    b6tm_00bbb_odBoxOk 2
      ⟨735, 737, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_275 :
    b6tm_00bbb_odBoxOk 2
      ⟨737, 739, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_276 :
    b6tm_00bbb_odBoxOk 2
      ⟨739, 741, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_277 :
    b6tm_00bbb_odBoxOk 2
      ⟨741, 743, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_278 :
    b6tm_00bbb_odBoxOk 2
      ⟨743, 745, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_279 :
    b6tm_00bbb_odBoxOk 2
      ⟨745, 747, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_280 :
    b6tm_00bbb_odBoxOk 2
      ⟨747, 749, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_281 :
    b6tm_00bbb_odBoxOk 2
      ⟨749, 751, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_282 :
    b6tm_00bbb_odBoxOk 2
      ⟨751, 753, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_283 :
    b6tm_00bbb_odBoxOk 2
      ⟨753, 755, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_284 :
    b6tm_00bbb_odBoxOk 2
      ⟨755, 757, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_285 :
    b6tm_00bbb_odBoxOk 2
      ⟨757, 759, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_286 :
    b6tm_00bbb_odBoxOk 2
      ⟨759, 761, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_287 :
    b6tm_00bbb_odBoxOk 2
      ⟨761, 763, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_288 :
    b6tm_00bbb_odBoxOk 2
      ⟨763, 765, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_289 :
    b6tm_00bbb_odBoxOk 2
      ⟨765, 767, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_290 :
    b6tm_00bbb_odBoxOk 2
      ⟨767, 769, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_291 :
    b6tm_00bbb_odBoxOk 2
      ⟨769, 771, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_292 :
    b6tm_00bbb_odBoxOk 2
      ⟨771, 773, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_293 :
    b6tm_00bbb_odBoxOk 2
      ⟨773, 775, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_294 :
    b6tm_00bbb_odBoxOk 2
      ⟨775, 777, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_295 :
    b6tm_00bbb_odBoxOk 2
      ⟨777, 779, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_296 :
    b6tm_00bbb_odBoxOk 2
      ⟨779, 781, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_297 :
    b6tm_00bbb_odBoxOk 2
      ⟨781, 783, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_298 :
    b6tm_00bbb_odBoxOk 2
      ⟨783, 785, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_299 :
    b6tm_00bbb_odBoxOk 2
      ⟨785, 787, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_300 :
    b6tm_00bbb_odBoxOk 2
      ⟨787, 789, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_301 :
    b6tm_00bbb_odBoxOk 2
      ⟨789, 791, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_302 :
    b6tm_00bbb_odBoxOk 2
      ⟨791, 793, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_303 :
    b6tm_00bbb_odBoxOk 2
      ⟨793, 795, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_304 :
    b6tm_00bbb_odBoxOk 2
      ⟨795, 797, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_305 :
    b6tm_00bbb_odBoxOk 2
      ⟨797, 799, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_306 :
    b6tm_00bbb_odBoxOk 2
      ⟨799, 801, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_307 :
    b6tm_00bbb_odBoxOk 2
      ⟨801, 803, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_308 :
    b6tm_00bbb_odBoxOk 2
      ⟨803, 805, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_309 :
    b6tm_00bbb_odBoxOk 2
      ⟨805, 807, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_310 :
    b6tm_00bbb_odBoxOk 2
      ⟨807, 809, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_311 :
    b6tm_00bbb_odBoxOk 2
      ⟨809, 811, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_312 :
    b6tm_00bbb_odBoxOk 2
      ⟨811, 813, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_313 :
    b6tm_00bbb_odBoxOk 2
      ⟨813, 815, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_314 :
    b6tm_00bbb_odBoxOk 2
      ⟨815, 817, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_315 :
    b6tm_00bbb_odBoxOk 2
      ⟨817, 819, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_316 :
    b6tm_00bbb_odBoxOk 2
      ⟨819, 821, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_317 :
    b6tm_00bbb_odBoxOk 2
      ⟨821, 823, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_318 :
    b6tm_00bbb_odBoxOk 2
      ⟨823, 825, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_319 :
    b6tm_00bbb_odBoxOk 2
      ⟨825, 826, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_320 :
    b6tm_00bbb_odBoxOk 2
      ⟨826, 827, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_321 :
    b6tm_00bbb_odBoxOk 2
      ⟨827, 828, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_322 :
    b6tm_00bbb_odBoxOk 2
      ⟨828, 829, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_323 :
    b6tm_00bbb_odBoxOk 2
      ⟨829, 830, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_324 :
    b6tm_00bbb_odBoxOk 2
      ⟨830, 831, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_325 :
    b6tm_00bbb_odBoxOk 2
      ⟨831, 832, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_326 :
    b6tm_00bbb_odBoxOk 2
      ⟨832, 833, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_327 :
    b6tm_00bbb_odBoxOk 2
      ⟨833, 834, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_328 :
    b6tm_00bbb_odBoxOk 2
      ⟨834, 835, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_329 :
    b6tm_00bbb_odBoxOk 2
      ⟨835, 836, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_330 :
    b6tm_00bbb_odBoxOk 2
      ⟨836, 837, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_331 :
    b6tm_00bbb_odBoxOk 2
      ⟨837, 838, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_332 :
    b6tm_00bbb_odBoxOk 2
      ⟨838, 839, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_333 :
    b6tm_00bbb_odBoxOk 2
      ⟨839, 840, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_334 :
    b6tm_00bbb_odBoxOk 2
      ⟨840, 841, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_335 :
    b6tm_00bbb_odBoxOk 2
      ⟨841, 842, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_336 :
    b6tm_00bbb_odBoxOk 2
      ⟨842, 843, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_337 :
    b6tm_00bbb_odBoxOk 2
      ⟨843, 844, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_338 :
    b6tm_00bbb_odBoxOk 2
      ⟨844, 845, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_339 :
    b6tm_00bbb_odBoxOk 2
      ⟨845, 846, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_340 :
    b6tm_00bbb_odBoxOk 2
      ⟨846, 847, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_341 :
    b6tm_00bbb_odBoxOk 2
      ⟨847, 848, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_342 :
    b6tm_00bbb_odBoxOk 2
      ⟨848, 849, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_343 :
    b6tm_00bbb_odBoxOk 2
      ⟨849, 850, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_344 :
    b6tm_00bbb_odBoxOk 2
      ⟨850, 851, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_345 :
    b6tm_00bbb_odBoxOk 2
      ⟨851, 852, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_346 :
    b6tm_00bbb_odBoxOk 2
      ⟨852, 853, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_347 :
    b6tm_00bbb_odBoxOk 2
      ⟨853, 854, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_348 :
    b6tm_00bbb_odBoxOk 2
      ⟨854, 855, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_349 :
    b6tm_00bbb_odBoxOk 2
      ⟨855, 856, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_350 :
    b6tm_00bbb_odBoxOk 2
      ⟨856, 857, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_351 :
    b6tm_00bbb_odBoxOk 2
      ⟨857, 858, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_352 :
    b6tm_00bbb_odBoxOk 2
      ⟨858, 859, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_353 :
    b6tm_00bbb_odBoxOk 2
      ⟨859, 860, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_354 :
    b6tm_00bbb_odBoxOk 2
      ⟨860, 861, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_355 :
    b6tm_00bbb_odBoxOk 2
      ⟨861, 862, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_356 :
    b6tm_00bbb_odBoxOk 2
      ⟨862, 863, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_357 :
    b6tm_00bbb_odBoxOk 2
      ⟨863, 864, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_358 :
    b6tm_00bbb_odBoxOk 2
      ⟨864, 865, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_359 :
    b6tm_00bbb_odBoxOk 2
      ⟨865, 866, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_360 :
    b6tm_00bbb_odBoxOk 2
      ⟨866, 867, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_361 :
    b6tm_00bbb_odBoxOk 2
      ⟨867, 868, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_362 :
    b6tm_00bbb_odBoxOk 2
      ⟨868, 869, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_363 :
    b6tm_00bbb_odBoxOk 2
      ⟨869, 870, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_364 :
    b6tm_00bbb_odBoxOk 2
      ⟨870, 871, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_365 :
    b6tm_00bbb_odBoxOk 2
      ⟨871, 872, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_366 :
    b6tm_00bbb_odBoxOk 2
      ⟨872, 873, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_367 :
    b6tm_00bbb_odBoxOk 2
      ⟨873, 874, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_368 :
    b6tm_00bbb_odBoxOk 2
      ⟨874, 875, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_369 :
    b6tm_00bbb_odBoxOk 2
      ⟨875, 876, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_370 :
    b6tm_00bbb_odBoxOk 2
      ⟨876, 877, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_371 :
    b6tm_00bbb_odBoxOk 2
      ⟨877, 878, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_372 :
    b6tm_00bbb_odBoxOk 2
      ⟨878, 879, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_373 :
    b6tm_00bbb_odBoxOk 2
      ⟨879, 880, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_374 :
    b6tm_00bbb_odBoxOk 2
      ⟨880, 881, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_375 :
    b6tm_00bbb_odBoxOk 2
      ⟨881, 882, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_376 :
    b6tm_00bbb_odBoxOk 2
      ⟨882, 883, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_377 :
    b6tm_00bbb_odBoxOk 2
      ⟨883, 884, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_378 :
    b6tm_00bbb_odBoxOk 2
      ⟨884, 885, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_379 :
    b6tm_00bbb_odBoxOk 2
      ⟨885, 886, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_380 :
    b6tm_00bbb_odBoxOk 2
      ⟨886, 887, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_381 :
    b6tm_00bbb_odBoxOk 2
      ⟨887, 888, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_382 :
    b6tm_00bbb_odBoxOk 2
      ⟨888, 889, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_383 :
    b6tm_00bbb_odBoxOk 2
      ⟨889, 890, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_384 :
    b6tm_00bbb_odBoxOk 2
      ⟨890, 891, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_385 :
    b6tm_00bbb_odBoxOk 2
      ⟨891, 892, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_386 :
    b6tm_00bbb_odBoxOk 2
      ⟨892, 893, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_387 :
    b6tm_00bbb_odBoxOk 2
      ⟨893, 894, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_388 :
    b6tm_00bbb_odBoxOk 2
      ⟨894, 895, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_389 :
    b6tm_00bbb_odBoxOk 2
      ⟨895, 896, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_390 :
    b6tm_00bbb_odBoxOk 2
      ⟨896, 897, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_391 :
    b6tm_00bbb_odBoxOk 2
      ⟨897, 898, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_392 :
    b6tm_00bbb_odBoxOk 2
      ⟨898, 899, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_393 :
    b6tm_00bbb_odBoxOk 2
      ⟨899, 900, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_394 :
    b6tm_00bbb_odBoxOk 2
      ⟨900, 901, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_395 :
    b6tm_00bbb_odBoxOk 2
      ⟨901, 902, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_396 :
    b6tm_00bbb_odBoxOk 2
      ⟨902, 903, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_397 :
    b6tm_00bbb_odBoxOk 2
      ⟨903, 904, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_398 :
    b6tm_00bbb_odBoxOk 2
      ⟨904, 905, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_399 :
    b6tm_00bbb_odBoxOk 2
      ⟨905, 906, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_400 :
    b6tm_00bbb_odBoxOk 2
      ⟨906, 907, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_401 :
    b6tm_00bbb_odBoxOk 2
      ⟨907, 908, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_402 :
    b6tm_00bbb_odBoxOk 2
      ⟨908, 909, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_403 :
    b6tm_00bbb_odBoxOk 2
      ⟨909, 910, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_404 :
    b6tm_00bbb_odBoxOk 2
      ⟨910, 911, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_405 :
    b6tm_00bbb_odBoxOk 2
      ⟨911, 912, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_406 :
    b6tm_00bbb_odBoxOk 2
      ⟨912, 913, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_407 :
    b6tm_00bbb_odBoxOk 2
      ⟨913, 914, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_408 :
    b6tm_00bbb_odBoxOk 2
      ⟨914, 915, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_409 :
    b6tm_00bbb_odBoxOk 2
      ⟨915, 916, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_410 :
    b6tm_00bbb_odBoxOk 2
      ⟨916, 917, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_411 :
    b6tm_00bbb_odBoxOk 2
      ⟨917, 918, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_412 :
    b6tm_00bbb_odBoxOk 2
      ⟨918, 919, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_413 :
    b6tm_00bbb_odBoxOk 2
      ⟨919, 920, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_414 :
    b6tm_00bbb_odBoxOk 2
      ⟨920, 921, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_415 :
    b6tm_00bbb_odBoxOk 2
      ⟨921, 922, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_416 :
    b6tm_00bbb_odBoxOk 2
      ⟨922, 923, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_417 :
    b6tm_00bbb_odBoxOk 2
      ⟨923, 924, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_418 :
    b6tm_00bbb_odBoxOk 2
      ⟨924, 925, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_419 :
    b6tm_00bbb_odBoxOk 2
      ⟨925, 926, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_420 :
    b6tm_00bbb_odBoxOk 2
      ⟨926, 927, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_421 :
    b6tm_00bbb_odBoxOk 2
      ⟨927, 928, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_422 :
    b6tm_00bbb_odBoxOk 2
      ⟨928, 929, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_423 :
    b6tm_00bbb_odBoxOk 2
      ⟨929, 930, 128, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_424 :
    b6tm_00bbb_odBoxOk 2
      ⟨930, 931, 128, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_425 :
    b6tm_00bbb_odBoxOk 2
      ⟨931, 932, 128, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_426 :
    b6tm_00bbb_odBoxOk 2
      ⟨932, 933, 128, 53, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_427 :
    b6tm_00bbb_odBoxOk 2
      ⟨933, 934, 128, 53, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_428 :
    b6tm_00bbb_odBoxOk 2
      ⟨1868, 1869, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_429 :
    b6tm_00bbb_odBoxOk 2
      ⟨1869, 1870, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_430 :
    b6tm_00bbb_odBoxOk 2
      ⟨1870, 1871, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_431 :
    b6tm_00bbb_odBoxOk 2
      ⟨1871, 1872, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_432 :
    b6tm_00bbb_odBoxOk 2
      ⟨1872, 1873, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_433 :
    b6tm_00bbb_odBoxOk 2
      ⟨1873, 1874, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_434 :
    b6tm_00bbb_odBoxOk 2
      ⟨1874, 1875, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_435 :
    b6tm_00bbb_odBoxOk 2
      ⟨1875, 1877, 256, 53, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_436 :
    b6tm_00bbb_odBoxOk 2
      ⟨1877, 1879, 256, 53, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_437 :
    b6tm_00bbb_odBoxOk 2
      ⟨1879, 1881, 256, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_438 :
    b6tm_00bbb_odBoxOk 2
      ⟨1881, 1883, 256, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_439 :
    b6tm_00bbb_odBoxOk 2
      ⟨1883, 1885, 256, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_440 :
    b6tm_00bbb_odBoxOk 2
      ⟨1885, 1887, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_441 :
    b6tm_00bbb_odBoxOk 2
      ⟨1887, 1889, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_442 :
    b6tm_00bbb_odBoxOk 2
      ⟨1889, 1891, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_443 :
    b6tm_00bbb_odBoxOk 2
      ⟨1891, 1893, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_444 :
    b6tm_00bbb_odBoxOk 2
      ⟨1893, 1895, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_445 :
    b6tm_00bbb_odBoxOk 2
      ⟨1895, 1897, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_446 :
    b6tm_00bbb_odBoxOk 2
      ⟨1897, 1899, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_447 :
    b6tm_00bbb_odBoxOk 2
      ⟨1899, 1901, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_448 :
    b6tm_00bbb_odBoxOk 2
      ⟨1901, 1903, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_449 :
    b6tm_00bbb_odBoxOk 2
      ⟨1903, 1905, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_450 :
    b6tm_00bbb_odBoxOk 2
      ⟨1905, 1907, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_451 :
    b6tm_00bbb_odBoxOk 2
      ⟨1907, 1909, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_452 :
    b6tm_00bbb_odBoxOk 2
      ⟨1909, 1911, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_453 :
    b6tm_00bbb_odBoxOk 2
      ⟨1911, 1913, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_454 :
    b6tm_00bbb_odBoxOk 2
      ⟨1913, 1915, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_455 :
    b6tm_00bbb_odBoxOk 2
      ⟨1915, 1917, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_456 :
    b6tm_00bbb_odBoxOk 2
      ⟨1917, 1919, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_457 :
    b6tm_00bbb_odBoxOk 2
      ⟨1919, 1921, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_458 :
    b6tm_00bbb_odBoxOk 2
      ⟨1921, 1923, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_459 :
    b6tm_00bbb_odBoxOk 2
      ⟨1923, 1925, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_460 :
    b6tm_00bbb_odBoxOk 2
      ⟨1925, 1927, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_461 :
    b6tm_00bbb_odBoxOk 2
      ⟨1927, 1929, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_462 :
    b6tm_00bbb_odBoxOk 2
      ⟨1929, 1931, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_463 :
    b6tm_00bbb_odBoxOk 2
      ⟨1931, 1933, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_464 :
    b6tm_00bbb_odBoxOk 2
      ⟨1933, 1935, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_465 :
    b6tm_00bbb_odBoxOk 2
      ⟨1935, 1937, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_466 :
    b6tm_00bbb_odBoxOk 2
      ⟨1937, 1939, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_467 :
    b6tm_00bbb_odBoxOk 2
      ⟨1939, 1941, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_468 :
    b6tm_00bbb_odBoxOk 2
      ⟨1941, 1943, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_469 :
    b6tm_00bbb_odBoxOk 2
      ⟨1943, 1945, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_470 :
    b6tm_00bbb_odBoxOk 2
      ⟨1945, 1947, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_471 :
    b6tm_00bbb_odBoxOk 2
      ⟨1947, 1949, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_472 :
    b6tm_00bbb_odBoxOk 2
      ⟨1949, 1951, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_473 :
    b6tm_00bbb_odBoxOk 2
      ⟨1951, 1953, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_474 :
    b6tm_00bbb_odBoxOk 2
      ⟨1953, 1955, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_475 :
    b6tm_00bbb_odBoxOk 2
      ⟨1955, 1957, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_476 :
    b6tm_00bbb_odBoxOk 2
      ⟨1957, 1959, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_477 :
    b6tm_00bbb_odBoxOk 2
      ⟨1959, 1961, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_478 :
    b6tm_00bbb_odBoxOk 2
      ⟨1961, 1963, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_479 :
    b6tm_00bbb_odBoxOk 2
      ⟨1963, 1965, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_480 :
    b6tm_00bbb_odBoxOk 2
      ⟨1965, 1967, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_481 :
    b6tm_00bbb_odBoxOk 2
      ⟨1967, 1969, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_482 :
    b6tm_00bbb_odBoxOk 2
      ⟨1969, 1971, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_483 :
    b6tm_00bbb_odBoxOk 2
      ⟨1971, 1973, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_484 :
    b6tm_00bbb_odBoxOk 2
      ⟨1973, 1975, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_485 :
    b6tm_00bbb_odBoxOk 2
      ⟨1975, 1977, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_486 :
    b6tm_00bbb_odBoxOk 2
      ⟨1977, 1979, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_487 :
    b6tm_00bbb_odBoxOk 2
      ⟨1979, 1981, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_488 :
    b6tm_00bbb_odBoxOk 2
      ⟨1981, 1983, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_489 :
    b6tm_00bbb_odBoxOk 2
      ⟨1983, 1985, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_490 :
    b6tm_00bbb_odBoxOk 2
      ⟨1985, 1987, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_491 :
    b6tm_00bbb_odBoxOk 2
      ⟨1987, 1989, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_492 :
    b6tm_00bbb_odBoxOk 2
      ⟨1989, 1991, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_493 :
    b6tm_00bbb_odBoxOk 2
      ⟨1991, 1993, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_494 :
    b6tm_00bbb_odBoxOk 2
      ⟨1993, 1995, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_495 :
    b6tm_00bbb_odBoxOk 2
      ⟨1995, 1997, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_496 :
    b6tm_00bbb_odBoxOk 2
      ⟨1997, 1999, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_497 :
    b6tm_00bbb_odBoxOk 2
      ⟨1999, 2001, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_498 :
    b6tm_00bbb_odBoxOk 2
      ⟨2001, 2003, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_499 :
    b6tm_00bbb_odBoxOk 2
      ⟨2003, 2005, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_500 :
    b6tm_00bbb_odBoxOk 2
      ⟨2005, 2007, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_501 :
    b6tm_00bbb_odBoxOk 2
      ⟨2007, 2009, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_502 :
    b6tm_00bbb_odBoxOk 2
      ⟨2009, 2011, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_503 :
    b6tm_00bbb_odBoxOk 2
      ⟨2011, 2013, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_504 :
    b6tm_00bbb_odBoxOk 2
      ⟨2013, 2015, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_505 :
    b6tm_00bbb_odBoxOk 2
      ⟨2015, 2017, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_506 :
    b6tm_00bbb_odBoxOk 2
      ⟨2017, 2019, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_507 :
    b6tm_00bbb_odBoxOk 2
      ⟨2019, 2021, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_508 :
    b6tm_00bbb_odBoxOk 2
      ⟨2021, 2023, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_509 :
    b6tm_00bbb_odBoxOk 2
      ⟨2023, 2025, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_510 :
    b6tm_00bbb_odBoxOk 2
      ⟨2025, 2027, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_511 :
    b6tm_00bbb_odBoxOk 2
      ⟨2027, 2029, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_512 :
    b6tm_00bbb_odBoxOk 2
      ⟨2029, 2031, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_513 :
    b6tm_00bbb_odBoxOk 2
      ⟨2031, 2033, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_514 :
    b6tm_00bbb_odBoxOk 2
      ⟨2033, 2035, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_515 :
    b6tm_00bbb_odBoxOk 2
      ⟨2035, 2037, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_516 :
    b6tm_00bbb_odBoxOk 2
      ⟨2037, 2039, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_517 :
    b6tm_00bbb_odBoxOk 2
      ⟨2039, 2041, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_518 :
    b6tm_00bbb_odBoxOk 2
      ⟨2041, 2043, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_519 :
    b6tm_00bbb_odBoxOk 2
      ⟨2043, 2045, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_520 :
    b6tm_00bbb_odBoxOk 2
      ⟨2045, 2047, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_521 :
    b6tm_00bbb_odBoxOk 2
      ⟨2047, 2049, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_522 :
    b6tm_00bbb_odBoxOk 2
      ⟨2049, 2051, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_523 :
    b6tm_00bbb_odBoxOk 2
      ⟨2051, 2053, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_524 :
    b6tm_00bbb_odBoxOk 2
      ⟨2053, 2057, 256, 52, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_525 :
    b6tm_00bbb_odBoxOk 2
      ⟨2057, 2061, 256, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_526 :
    b6tm_00bbb_odBoxOk 2
      ⟨2061, 2065, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_527 :
    b6tm_00bbb_odBoxOk 2
      ⟨2065, 2069, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_528 :
    b6tm_00bbb_odBoxOk 2
      ⟨2069, 2073, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_529 :
    b6tm_00bbb_odBoxOk 2
      ⟨2073, 2077, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_530 :
    b6tm_00bbb_odBoxOk 2
      ⟨2077, 2081, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_531 :
    b6tm_00bbb_odBoxOk 2
      ⟨2081, 2085, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_532 :
    b6tm_00bbb_odBoxOk 2
      ⟨2085, 2089, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_533 :
    b6tm_00bbb_odBoxOk 2
      ⟨2089, 2093, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_534 :
    b6tm_00bbb_odBoxOk 2
      ⟨2093, 2097, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_535 :
    b6tm_00bbb_odBoxOk 2
      ⟨2097, 2101, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_536 :
    b6tm_00bbb_odBoxOk 2
      ⟨2101, 2105, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_537 :
    b6tm_00bbb_odBoxOk 2
      ⟨2105, 2109, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_538 :
    b6tm_00bbb_odBoxOk 2
      ⟨2109, 2113, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_539 :
    b6tm_00bbb_odBoxOk 2
      ⟨2113, 2117, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_540 :
    b6tm_00bbb_odBoxOk 2
      ⟨2117, 2121, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_541 :
    b6tm_00bbb_odBoxOk 2
      ⟨2121, 2125, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_542 :
    b6tm_00bbb_odBoxOk 2
      ⟨2125, 2129, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_543 :
    b6tm_00bbb_odBoxOk 2
      ⟨2129, 2133, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_544 :
    b6tm_00bbb_odBoxOk 2
      ⟨2133, 2137, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_545 :
    b6tm_00bbb_odBoxOk 2
      ⟨2137, 2141, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_546 :
    b6tm_00bbb_odBoxOk 2
      ⟨2141, 2145, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_547 :
    b6tm_00bbb_odBoxOk 2
      ⟨2145, 2149, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_548 :
    b6tm_00bbb_odBoxOk 2
      ⟨2149, 2153, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_549 :
    b6tm_00bbb_odBoxOk 2
      ⟨2153, 2157, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_550 :
    b6tm_00bbb_odBoxOk 2
      ⟨2157, 2161, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_551 :
    b6tm_00bbb_odBoxOk 2
      ⟨2161, 2165, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_552 :
    b6tm_00bbb_odBoxOk 2
      ⟨2165, 2169, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_553 :
    b6tm_00bbb_odBoxOk 2
      ⟨2169, 2173, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_554 :
    b6tm_00bbb_odBoxOk 2
      ⟨2173, 2177, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_555 :
    b6tm_00bbb_odBoxOk 2
      ⟨2177, 2181, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_556 :
    b6tm_00bbb_odBoxOk 2
      ⟨2181, 2185, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_557 :
    b6tm_00bbb_odBoxOk 2
      ⟨2185, 2189, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_558 :
    b6tm_00bbb_odBoxOk 2
      ⟨2189, 2193, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_559 :
    b6tm_00bbb_odBoxOk 2
      ⟨2193, 2197, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_560 :
    b6tm_00bbb_odBoxOk 2
      ⟨2197, 2201, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_561 :
    b6tm_00bbb_odBoxOk 2
      ⟨2201, 2205, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_562 :
    b6tm_00bbb_odBoxOk 2
      ⟨2205, 2209, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_563 :
    b6tm_00bbb_odBoxOk 2
      ⟨2209, 2213, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_564 :
    b6tm_00bbb_odBoxOk 2
      ⟨2213, 2217, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_565 :
    b6tm_00bbb_odBoxOk 2
      ⟨2217, 2221, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_566 :
    b6tm_00bbb_odBoxOk 2
      ⟨2221, 2225, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_567 :
    b6tm_00bbb_odBoxOk 2
      ⟨2225, 2229, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_568 :
    b6tm_00bbb_odBoxOk 2
      ⟨2229, 2233, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_569 :
    b6tm_00bbb_odBoxOk 2
      ⟨2233, 2237, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_570 :
    b6tm_00bbb_odBoxOk 2
      ⟨2237, 2241, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_571 :
    b6tm_00bbb_odBoxOk 2
      ⟨2241, 2245, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_572 :
    b6tm_00bbb_odBoxOk 2
      ⟨2245, 2249, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_573 :
    b6tm_00bbb_odBoxOk 2
      ⟨2249, 2253, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_574 :
    b6tm_00bbb_odBoxOk 2
      ⟨2253, 2257, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_575 :
    b6tm_00bbb_odBoxOk 2
      ⟨2257, 2261, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_576 :
    b6tm_00bbb_odBoxOk 2
      ⟨2261, 2265, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_577 :
    b6tm_00bbb_odBoxOk 2
      ⟨2265, 2269, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_578 :
    b6tm_00bbb_odBoxOk 2
      ⟨2269, 2273, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_579 :
    b6tm_00bbb_odBoxOk 2
      ⟨2273, 2277, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_580 :
    b6tm_00bbb_odBoxOk 2
      ⟨2277, 2281, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_581 :
    b6tm_00bbb_odBoxOk 2
      ⟨2281, 2285, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_582 :
    b6tm_00bbb_odBoxOk 2
      ⟨2285, 2289, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_583 :
    b6tm_00bbb_odBoxOk 2
      ⟨2289, 2293, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_584 :
    b6tm_00bbb_odBoxOk 2
      ⟨2293, 2297, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_585 :
    b6tm_00bbb_odBoxOk 2
      ⟨2297, 2301, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_586 :
    b6tm_00bbb_odBoxOk 2
      ⟨2301, 2305, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_587 :
    b6tm_00bbb_odBoxOk 2
      ⟨2305, 2309, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_588 :
    b6tm_00bbb_odBoxOk 2
      ⟨2309, 2313, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_589 :
    b6tm_00bbb_odBoxOk 2
      ⟨2313, 2317, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_590 :
    b6tm_00bbb_odBoxOk 2
      ⟨2317, 2321, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_591 :
    b6tm_00bbb_odBoxOk 2
      ⟨2321, 2325, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_592 :
    b6tm_00bbb_odBoxOk 2
      ⟨2325, 2329, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_593 :
    b6tm_00bbb_odBoxOk 2
      ⟨2329, 2333, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_594 :
    b6tm_00bbb_odBoxOk 2
      ⟨2333, 2337, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_595 :
    b6tm_00bbb_odBoxOk 2
      ⟨2337, 2341, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_596 :
    b6tm_00bbb_odBoxOk 2
      ⟨2341, 2345, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_597 :
    b6tm_00bbb_odBoxOk 2
      ⟨2345, 2349, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_598 :
    b6tm_00bbb_odBoxOk 2
      ⟨2349, 2353, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_599 :
    b6tm_00bbb_odBoxOk 2
      ⟨2353, 2357, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_600 :
    b6tm_00bbb_odBoxOk 2
      ⟨2357, 2361, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_601 :
    b6tm_00bbb_odBoxOk 2
      ⟨2361, 2365, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_602 :
    b6tm_00bbb_odBoxOk 2
      ⟨2365, 2369, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_603 :
    b6tm_00bbb_odBoxOk 2
      ⟨2369, 2373, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_604 :
    b6tm_00bbb_odBoxOk 2
      ⟨2373, 2377, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_605 :
    b6tm_00bbb_odBoxOk 2
      ⟨2377, 2381, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_606 :
    b6tm_00bbb_odBoxOk 2
      ⟨2381, 2385, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_607 :
    b6tm_00bbb_odBoxOk 2
      ⟨2385, 2389, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_608 :
    b6tm_00bbb_odBoxOk 2
      ⟨2389, 2393, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_609 :
    b6tm_00bbb_odBoxOk 2
      ⟨2393, 2397, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_610 :
    b6tm_00bbb_odBoxOk 2
      ⟨2397, 2401, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_611 :
    b6tm_00bbb_odBoxOk 2
      ⟨2401, 2405, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_612 :
    b6tm_00bbb_odBoxOk 2
      ⟨2405, 2409, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_613 :
    b6tm_00bbb_odBoxOk 2
      ⟨2409, 2413, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_614 :
    b6tm_00bbb_odBoxOk 2
      ⟨2413, 2417, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_615 :
    b6tm_00bbb_odBoxOk 2
      ⟨2417, 2421, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_616 :
    b6tm_00bbb_odBoxOk 2
      ⟨2421, 2425, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_617 :
    b6tm_00bbb_odBoxOk 2
      ⟨2425, 2429, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_618 :
    b6tm_00bbb_odBoxOk 2
      ⟨2429, 2433, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_619 :
    b6tm_00bbb_odBoxOk 2
      ⟨2433, 2437, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_620 :
    b6tm_00bbb_odBoxOk 2
      ⟨2437, 2441, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_621 :
    b6tm_00bbb_odBoxOk 2
      ⟨2441, 2445, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_622 :
    b6tm_00bbb_odBoxOk 2
      ⟨2445, 2449, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_623 :
    b6tm_00bbb_odBoxOk 2
      ⟨2449, 2453, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_624 :
    b6tm_00bbb_odBoxOk 2
      ⟨2453, 2457, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_625 :
    b6tm_00bbb_odBoxOk 2
      ⟨2457, 2461, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_626 :
    b6tm_00bbb_odBoxOk 2
      ⟨2461, 2465, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_627 :
    b6tm_00bbb_odBoxOk 2
      ⟨2465, 2469, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_628 :
    b6tm_00bbb_odBoxOk 2
      ⟨2469, 2473, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_629 :
    b6tm_00bbb_odBoxOk 2
      ⟨2473, 2477, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_630 :
    b6tm_00bbb_odBoxOk 2
      ⟨2477, 2481, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_631 :
    b6tm_00bbb_odBoxOk 2
      ⟨2481, 2485, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_632 :
    b6tm_00bbb_odBoxOk 2
      ⟨2485, 2489, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_633 :
    b6tm_00bbb_odBoxOk 2
      ⟨2489, 2493, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_634 :
    b6tm_00bbb_odBoxOk 2
      ⟨2493, 2497, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_635 :
    b6tm_00bbb_odBoxOk 2
      ⟨2497, 2501, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_636 :
    b6tm_00bbb_odBoxOk 2
      ⟨2501, 2505, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_637 :
    b6tm_00bbb_odBoxOk 2
      ⟨2505, 2509, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_638 :
    b6tm_00bbb_odBoxOk 2
      ⟨2509, 2513, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_639 :
    b6tm_00bbb_odBoxOk 2
      ⟨2513, 2517, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_640 :
    b6tm_00bbb_odBoxOk 2
      ⟨2517, 2521, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_641 :
    b6tm_00bbb_odBoxOk 2
      ⟨2521, 2525, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_642 :
    b6tm_00bbb_odBoxOk 2
      ⟨2525, 2529, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_643 :
    b6tm_00bbb_odBoxOk 2
      ⟨2529, 2533, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_644 :
    b6tm_00bbb_odBoxOk 2
      ⟨2533, 2537, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_645 :
    b6tm_00bbb_odBoxOk 2
      ⟨2537, 2541, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_646 :
    b6tm_00bbb_odBoxOk 2
      ⟨2541, 2545, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_647 :
    b6tm_00bbb_odBoxOk 2
      ⟨2545, 2549, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_648 :
    b6tm_00bbb_odBoxOk 2
      ⟨2549, 2553, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_649 :
    b6tm_00bbb_odBoxOk 2
      ⟨2553, 2557, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_650 :
    b6tm_00bbb_odBoxOk 2
      ⟨2557, 2561, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_651 :
    b6tm_00bbb_odBoxOk 2
      ⟨2561, 2565, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_652 :
    b6tm_00bbb_odBoxOk 2
      ⟨2565, 2569, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_653 :
    b6tm_00bbb_odBoxOk 2
      ⟨2569, 2573, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_654 :
    b6tm_00bbb_odBoxOk 2
      ⟨2573, 2577, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_655 :
    b6tm_00bbb_odBoxOk 2
      ⟨2577, 2581, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_656 :
    b6tm_00bbb_odBoxOk 2
      ⟨2581, 2585, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_657 :
    b6tm_00bbb_odBoxOk 2
      ⟨2585, 2589, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_658 :
    b6tm_00bbb_odBoxOk 2
      ⟨2589, 2593, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_659 :
    b6tm_00bbb_odBoxOk 2
      ⟨2593, 2597, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_660 :
    b6tm_00bbb_odBoxOk 2
      ⟨2597, 2601, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_661 :
    b6tm_00bbb_odBoxOk 2
      ⟨2601, 2605, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_662 :
    b6tm_00bbb_odBoxOk 2
      ⟨2605, 2609, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_663 :
    b6tm_00bbb_odBoxOk 2
      ⟨2609, 2613, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_664 :
    b6tm_00bbb_odBoxOk 2
      ⟨2613, 2617, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_665 :
    b6tm_00bbb_odBoxOk 2
      ⟨2617, 2621, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_666 :
    b6tm_00bbb_odBoxOk 2
      ⟨2621, 2625, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_667 :
    b6tm_00bbb_odBoxOk 2
      ⟨2625, 2629, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_668 :
    b6tm_00bbb_odBoxOk 2
      ⟨2629, 2633, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_669 :
    b6tm_00bbb_odBoxOk 2
      ⟨2633, 2637, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_670 :
    b6tm_00bbb_odBoxOk 2
      ⟨2637, 2641, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_671 :
    b6tm_00bbb_odBoxOk 2
      ⟨2641, 2645, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_672 :
    b6tm_00bbb_odBoxOk 2
      ⟨2645, 2649, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_673 :
    b6tm_00bbb_odBoxOk 2
      ⟨2649, 2653, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_674 :
    b6tm_00bbb_odBoxOk 2
      ⟨2653, 2657, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_675 :
    b6tm_00bbb_odBoxOk 2
      ⟨2657, 2661, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_676 :
    b6tm_00bbb_odBoxOk 2
      ⟨2661, 2665, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_677 :
    b6tm_00bbb_odBoxOk 2
      ⟨2665, 2669, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_678 :
    b6tm_00bbb_odBoxOk 2
      ⟨2669, 2673, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_679 :
    b6tm_00bbb_odBoxOk 2
      ⟨2673, 2677, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_680 :
    b6tm_00bbb_odBoxOk 2
      ⟨2677, 2681, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_681 :
    b6tm_00bbb_odBoxOk 2
      ⟨2681, 2685, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_682 :
    b6tm_00bbb_odBoxOk 2
      ⟨2685, 2689, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_683 :
    b6tm_00bbb_odBoxOk 2
      ⟨2689, 2693, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_684 :
    b6tm_00bbb_odBoxOk 2
      ⟨2693, 2697, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_685 :
    b6tm_00bbb_odBoxOk 2
      ⟨2697, 2701, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_686 :
    b6tm_00bbb_odBoxOk 2
      ⟨2701, 2705, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_687 :
    b6tm_00bbb_odBoxOk 2
      ⟨2705, 2709, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_688 :
    b6tm_00bbb_odBoxOk 2
      ⟨2709, 2713, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_689 :
    b6tm_00bbb_odBoxOk 2
      ⟨2713, 2717, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_690 :
    b6tm_00bbb_odBoxOk 2
      ⟨2717, 2721, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_691 :
    b6tm_00bbb_odBoxOk 2
      ⟨2721, 2725, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_692 :
    b6tm_00bbb_odBoxOk 2
      ⟨2725, 2729, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_693 :
    b6tm_00bbb_odBoxOk 2
      ⟨2729, 2733, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_694 :
    b6tm_00bbb_odBoxOk 2
      ⟨2733, 2737, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_695 :
    b6tm_00bbb_odBoxOk 2
      ⟨2737, 2741, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_696 :
    b6tm_00bbb_odBoxOk 2
      ⟨2741, 2745, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_697 :
    b6tm_00bbb_odBoxOk 2
      ⟨2745, 2749, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_698 :
    b6tm_00bbb_odBoxOk 2
      ⟨2749, 2753, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_699 :
    b6tm_00bbb_odBoxOk 2
      ⟨2753, 2757, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_700 :
    b6tm_00bbb_odBoxOk 2
      ⟨2757, 2761, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_701 :
    b6tm_00bbb_odBoxOk 2
      ⟨2761, 2765, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_702 :
    b6tm_00bbb_odBoxOk 2
      ⟨2765, 2769, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_703 :
    b6tm_00bbb_odBoxOk 2
      ⟨2769, 2773, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_704 :
    b6tm_00bbb_odBoxOk 2
      ⟨2773, 2777, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_705 :
    b6tm_00bbb_odBoxOk 2
      ⟨2777, 2781, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_706 :
    b6tm_00bbb_odBoxOk 2
      ⟨2781, 2785, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_707 :
    b6tm_00bbb_odBoxOk 2
      ⟨2785, 2789, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_708 :
    b6tm_00bbb_odBoxOk 2
      ⟨2789, 2793, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_709 :
    b6tm_00bbb_odBoxOk 2
      ⟨2793, 2797, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_710 :
    b6tm_00bbb_odBoxOk 2
      ⟨2797, 2801, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_711 :
    b6tm_00bbb_odBoxOk 2
      ⟨2801, 2805, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_712 :
    b6tm_00bbb_odBoxOk 2
      ⟨2805, 2809, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_713 :
    b6tm_00bbb_odBoxOk 2
      ⟨2809, 2813, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_714 :
    b6tm_00bbb_odBoxOk 2
      ⟨2813, 2817, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_715 :
    b6tm_00bbb_odBoxOk 2
      ⟨2817, 2821, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_716 :
    b6tm_00bbb_odBoxOk 2
      ⟨2821, 2825, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_717 :
    b6tm_00bbb_odBoxOk 2
      ⟨2825, 2829, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_718 :
    b6tm_00bbb_odBoxOk 2
      ⟨2829, 2833, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_719 :
    b6tm_00bbb_odBoxOk 2
      ⟨2833, 2837, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_720 :
    b6tm_00bbb_odBoxOk 2
      ⟨2837, 2841, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_721 :
    b6tm_00bbb_odBoxOk 2
      ⟨2841, 2845, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_722 :
    b6tm_00bbb_odBoxOk 2
      ⟨2845, 2849, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_723 :
    b6tm_00bbb_odBoxOk 2
      ⟨2849, 2853, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_724 :
    b6tm_00bbb_odBoxOk 2
      ⟨2853, 2857, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_725 :
    b6tm_00bbb_odBoxOk 2
      ⟨2857, 2861, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_726 :
    b6tm_00bbb_odBoxOk 2
      ⟨2861, 2865, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_727 :
    b6tm_00bbb_odBoxOk 2
      ⟨2865, 2869, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_728 :
    b6tm_00bbb_odBoxOk 2
      ⟨2869, 2873, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_729 :
    b6tm_00bbb_odBoxOk 2
      ⟨2873, 2877, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_730 :
    b6tm_00bbb_odBoxOk 2
      ⟨2877, 2881, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_731 :
    b6tm_00bbb_odBoxOk 2
      ⟨2881, 2885, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_732 :
    b6tm_00bbb_odBoxOk 2
      ⟨2885, 2889, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_733 :
    b6tm_00bbb_odBoxOk 2
      ⟨2889, 2893, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_734 :
    b6tm_00bbb_odBoxOk 2
      ⟨2893, 2897, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_735 :
    b6tm_00bbb_odBoxOk 2
      ⟨2897, 2901, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_736 :
    b6tm_00bbb_odBoxOk 2
      ⟨2901, 2905, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_737 :
    b6tm_00bbb_odBoxOk 2
      ⟨2905, 2909, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_738 :
    b6tm_00bbb_odBoxOk 2
      ⟨2909, 2913, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_739 :
    b6tm_00bbb_odBoxOk 2
      ⟨2913, 2917, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_740 :
    b6tm_00bbb_odBoxOk 2
      ⟨2917, 2921, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_741 :
    b6tm_00bbb_odBoxOk 2
      ⟨2921, 2925, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_742 :
    b6tm_00bbb_odBoxOk 2
      ⟨2925, 2929, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_743 :
    b6tm_00bbb_odBoxOk 2
      ⟨2929, 2933, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_744 :
    b6tm_00bbb_odBoxOk 2
      ⟨2933, 2937, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_745 :
    b6tm_00bbb_odBoxOk 2
      ⟨2937, 2941, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_746 :
    b6tm_00bbb_odBoxOk 2
      ⟨2941, 2945, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_747 :
    b6tm_00bbb_odBoxOk 2
      ⟨2945, 2949, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_748 :
    b6tm_00bbb_odBoxOk 2
      ⟨2949, 2953, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_749 :
    b6tm_00bbb_odBoxOk 2
      ⟨2953, 2957, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_750 :
    b6tm_00bbb_odBoxOk 2
      ⟨2957, 2961, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_751 :
    b6tm_00bbb_odBoxOk 2
      ⟨2961, 2965, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_752 :
    b6tm_00bbb_odBoxOk 2
      ⟨2965, 2969, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_753 :
    b6tm_00bbb_odBoxOk 2
      ⟨2969, 2973, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_754 :
    b6tm_00bbb_odBoxOk 2
      ⟨2973, 2977, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_755 :
    b6tm_00bbb_odBoxOk 2
      ⟨2977, 2981, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_756 :
    b6tm_00bbb_odBoxOk 2
      ⟨2981, 2985, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_757 :
    b6tm_00bbb_odBoxOk 2
      ⟨2985, 2989, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_758 :
    b6tm_00bbb_odBoxOk 2
      ⟨2989, 2993, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_759 :
    b6tm_00bbb_odBoxOk 2
      ⟨2993, 2997, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_760 :
    b6tm_00bbb_odBoxOk 2
      ⟨2997, 3001, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_761 :
    b6tm_00bbb_odBoxOk 2
      ⟨3001, 3005, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_762 :
    b6tm_00bbb_odBoxOk 2
      ⟨3005, 3009, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_763 :
    b6tm_00bbb_odBoxOk 2
      ⟨3009, 3013, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_764 :
    b6tm_00bbb_odBoxOk 2
      ⟨3013, 3017, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_765 :
    b6tm_00bbb_odBoxOk 2
      ⟨3017, 3021, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_766 :
    b6tm_00bbb_odBoxOk 2
      ⟨3021, 3025, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_767 :
    b6tm_00bbb_odBoxOk 2
      ⟨3025, 3029, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_768 :
    b6tm_00bbb_odBoxOk 2
      ⟨3029, 3033, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_769 :
    b6tm_00bbb_odBoxOk 2
      ⟨3033, 3037, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_770 :
    b6tm_00bbb_odBoxOk 2
      ⟨3037, 3041, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_771 :
    b6tm_00bbb_odBoxOk 2
      ⟨3041, 3045, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_772 :
    b6tm_00bbb_odBoxOk 2
      ⟨3045, 3049, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_773 :
    b6tm_00bbb_odBoxOk 2
      ⟨3049, 3053, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_774 :
    b6tm_00bbb_odBoxOk 2
      ⟨3053, 3057, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_775 :
    b6tm_00bbb_odBoxOk 2
      ⟨3057, 3061, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_776 :
    b6tm_00bbb_odBoxOk 2
      ⟨3061, 3065, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_777 :
    b6tm_00bbb_odBoxOk 2
      ⟨3065, 3069, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_778 :
    b6tm_00bbb_odBoxOk 2
      ⟨3069, 3073, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_779 :
    b6tm_00bbb_odBoxOk 2
      ⟨3073, 3077, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_780 :
    b6tm_00bbb_odBoxOk 2
      ⟨3077, 3081, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_781 :
    b6tm_00bbb_odBoxOk 2
      ⟨3081, 3085, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_782 :
    b6tm_00bbb_odBoxOk 2
      ⟨3085, 3089, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_783 :
    b6tm_00bbb_odBoxOk 2
      ⟨3089, 3093, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_784 :
    b6tm_00bbb_odBoxOk 2
      ⟨3093, 3097, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_785 :
    b6tm_00bbb_odBoxOk 2
      ⟨3097, 3101, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_786 :
    b6tm_00bbb_odBoxOk 2
      ⟨3101, 3105, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_787 :
    b6tm_00bbb_odBoxOk 2
      ⟨3105, 3109, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_788 :
    b6tm_00bbb_odBoxOk 2
      ⟨3109, 3113, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_789 :
    b6tm_00bbb_odBoxOk 2
      ⟨3113, 3117, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_790 :
    b6tm_00bbb_odBoxOk 2
      ⟨3117, 3121, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_791 :
    b6tm_00bbb_odBoxOk 2
      ⟨3121, 3125, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_792 :
    b6tm_00bbb_odBoxOk 2
      ⟨3125, 3129, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_793 :
    b6tm_00bbb_odBoxOk 2
      ⟨3129, 3133, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_794 :
    b6tm_00bbb_odBoxOk 2
      ⟨3133, 3137, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_795 :
    b6tm_00bbb_odBoxOk 2
      ⟨3137, 3141, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_796 :
    b6tm_00bbb_odBoxOk 2
      ⟨3141, 3145, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_797 :
    b6tm_00bbb_odBoxOk 2
      ⟨3145, 3149, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_798 :
    b6tm_00bbb_odBoxOk 2
      ⟨3149, 3153, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_799 :
    b6tm_00bbb_odBoxOk 2
      ⟨3153, 3157, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_800 :
    b6tm_00bbb_odBoxOk 2
      ⟨3157, 3161, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_801 :
    b6tm_00bbb_odBoxOk 2
      ⟨3161, 3165, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_802 :
    b6tm_00bbb_odBoxOk 2
      ⟨3165, 3169, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_803 :
    b6tm_00bbb_odBoxOk 2
      ⟨3169, 3173, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_804 :
    b6tm_00bbb_odBoxOk 2
      ⟨3173, 3177, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_805 :
    b6tm_00bbb_odBoxOk 2
      ⟨3177, 3181, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_806 :
    b6tm_00bbb_odBoxOk 2
      ⟨3181, 3185, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_807 :
    b6tm_00bbb_odBoxOk 2
      ⟨3185, 3189, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_808 :
    b6tm_00bbb_odBoxOk 2
      ⟨3189, 3193, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_809 :
    b6tm_00bbb_odBoxOk 2
      ⟨3193, 3197, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_810 :
    b6tm_00bbb_odBoxOk 2
      ⟨3197, 3201, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_811 :
    b6tm_00bbb_odBoxOk 2
      ⟨3201, 3205, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_812 :
    b6tm_00bbb_odBoxOk 2
      ⟨3205, 3209, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_813 :
    b6tm_00bbb_odBoxOk 2
      ⟨3209, 3213, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_814 :
    b6tm_00bbb_odBoxOk 2
      ⟨3213, 3217, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_815 :
    b6tm_00bbb_odBoxOk 2
      ⟨3217, 3221, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_816 :
    b6tm_00bbb_odBoxOk 2
      ⟨3221, 3225, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_817 :
    b6tm_00bbb_odBoxOk 2
      ⟨3225, 3229, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_818 :
    b6tm_00bbb_odBoxOk 2
      ⟨3229, 3233, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_819 :
    b6tm_00bbb_odBoxOk 2
      ⟨3233, 3237, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_820 :
    b6tm_00bbb_odBoxOk 2
      ⟨3237, 3241, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_821 :
    b6tm_00bbb_odBoxOk 2
      ⟨3241, 3245, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_822 :
    b6tm_00bbb_odBoxOk 2
      ⟨3245, 3249, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_823 :
    b6tm_00bbb_odBoxOk 2
      ⟨3249, 3253, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_824 :
    b6tm_00bbb_odBoxOk 2
      ⟨3253, 3257, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_825 :
    b6tm_00bbb_odBoxOk 2
      ⟨3257, 3261, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_826 :
    b6tm_00bbb_odBoxOk 2
      ⟨3261, 3265, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_827 :
    b6tm_00bbb_odBoxOk 2
      ⟨3265, 3269, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_828 :
    b6tm_00bbb_odBoxOk 2
      ⟨3269, 3273, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_829 :
    b6tm_00bbb_odBoxOk 2
      ⟨3273, 3277, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_830 :
    b6tm_00bbb_odBoxOk 2
      ⟨3277, 3281, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_831 :
    b6tm_00bbb_odBoxOk 2
      ⟨3281, 3285, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_832 :
    b6tm_00bbb_odBoxOk 2
      ⟨3285, 3289, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_833 :
    b6tm_00bbb_odBoxOk 2
      ⟨3289, 3293, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_834 :
    b6tm_00bbb_odBoxOk 2
      ⟨3293, 3297, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_835 :
    b6tm_00bbb_odBoxOk 2
      ⟨3297, 3301, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_836 :
    b6tm_00bbb_odBoxOk 2
      ⟨3301, 3305, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_837 :
    b6tm_00bbb_odBoxOk 2
      ⟨3305, 3309, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_838 :
    b6tm_00bbb_odBoxOk 2
      ⟨3309, 3313, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_839 :
    b6tm_00bbb_odBoxOk 2
      ⟨3313, 3317, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_840 :
    b6tm_00bbb_odBoxOk 2
      ⟨3317, 3321, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_841 :
    b6tm_00bbb_odBoxOk 2
      ⟨3321, 3325, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_842 :
    b6tm_00bbb_odBoxOk 2
      ⟨3325, 3329, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_843 :
    b6tm_00bbb_odBoxOk 2
      ⟨3329, 3333, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_844 :
    b6tm_00bbb_odBoxOk 2
      ⟨3333, 3337, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_845 :
    b6tm_00bbb_odBoxOk 2
      ⟨3337, 3341, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_846 :
    b6tm_00bbb_odBoxOk 2
      ⟨3341, 3345, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_847 :
    b6tm_00bbb_odBoxOk 2
      ⟨3345, 3349, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_848 :
    b6tm_00bbb_odBoxOk 2
      ⟨3349, 3353, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_849 :
    b6tm_00bbb_odBoxOk 2
      ⟨3353, 3357, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_850 :
    b6tm_00bbb_odBoxOk 2
      ⟨3357, 3361, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_851 :
    b6tm_00bbb_odBoxOk 2
      ⟨3361, 3365, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_852 :
    b6tm_00bbb_odBoxOk 2
      ⟨3365, 3369, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_853 :
    b6tm_00bbb_odBoxOk 2
      ⟨3369, 3373, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_854 :
    b6tm_00bbb_odBoxOk 2
      ⟨3373, 3377, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_855 :
    b6tm_00bbb_odBoxOk 2
      ⟨3377, 3381, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_856 :
    b6tm_00bbb_odBoxOk 2
      ⟨3381, 3385, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_857 :
    b6tm_00bbb_odBoxOk 2
      ⟨3385, 3389, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_858 :
    b6tm_00bbb_odBoxOk 2
      ⟨3389, 3393, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_859 :
    b6tm_00bbb_odBoxOk 2
      ⟨3393, 3397, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_860 :
    b6tm_00bbb_odBoxOk 2
      ⟨3397, 3401, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_861 :
    b6tm_00bbb_odBoxOk 2
      ⟨3401, 3405, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_862 :
    b6tm_00bbb_odBoxOk 2
      ⟨3405, 3409, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_863 :
    b6tm_00bbb_odBoxOk 2
      ⟨3409, 3413, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_864 :
    b6tm_00bbb_odBoxOk 2
      ⟨3413, 3417, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_865 :
    b6tm_00bbb_odBoxOk 2
      ⟨3417, 3421, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_866 :
    b6tm_00bbb_odBoxOk 2
      ⟨3421, 3425, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_867 :
    b6tm_00bbb_odBoxOk 2
      ⟨3425, 3429, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_868 :
    b6tm_00bbb_odBoxOk 2
      ⟨3429, 3433, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_869 :
    b6tm_00bbb_odBoxOk 2
      ⟨3433, 3437, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_870 :
    b6tm_00bbb_odBoxOk 2
      ⟨3437, 3441, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_871 :
    b6tm_00bbb_odBoxOk 2
      ⟨3441, 3445, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_872 :
    b6tm_00bbb_odBoxOk 2
      ⟨3445, 3449, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_873 :
    b6tm_00bbb_odBoxOk 2
      ⟨3449, 3453, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_874 :
    b6tm_00bbb_odBoxOk 2
      ⟨3453, 3457, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_875 :
    b6tm_00bbb_odBoxOk 2
      ⟨3457, 3461, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_876 :
    b6tm_00bbb_odBoxOk 2
      ⟨3461, 3465, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_877 :
    b6tm_00bbb_odBoxOk 2
      ⟨3465, 3469, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_878 :
    b6tm_00bbb_odBoxOk 2
      ⟨3469, 3477, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_879 :
    b6tm_00bbb_odBoxOk 2
      ⟨3477, 3485, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_880 :
    b6tm_00bbb_odBoxOk 2
      ⟨3485, 3493, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_881 :
    b6tm_00bbb_odBoxOk 2
      ⟨3493, 3501, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_882 :
    b6tm_00bbb_odBoxOk 2
      ⟨3501, 3509, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_883 :
    b6tm_00bbb_odBoxOk 2
      ⟨3509, 3517, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_884 :
    b6tm_00bbb_odBoxOk 2
      ⟨3517, 3525, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_885 :
    b6tm_00bbb_odBoxOk 2
      ⟨3525, 3533, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_886 :
    b6tm_00bbb_odBoxOk 2
      ⟨3533, 3541, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_887 :
    b6tm_00bbb_odBoxOk 2
      ⟨3541, 3549, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_888 :
    b6tm_00bbb_odBoxOk 2
      ⟨3549, 3557, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_889 :
    b6tm_00bbb_odBoxOk 2
      ⟨3557, 3565, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_890 :
    b6tm_00bbb_odBoxOk 2
      ⟨3565, 3573, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_891 :
    b6tm_00bbb_odBoxOk 2
      ⟨3573, 3581, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_892 :
    b6tm_00bbb_odBoxOk 2
      ⟨3581, 3589, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_893 :
    b6tm_00bbb_odBoxOk 2
      ⟨3589, 3597, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_894 :
    b6tm_00bbb_odBoxOk 2
      ⟨3597, 3605, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_895 :
    b6tm_00bbb_odBoxOk 2
      ⟨3605, 3613, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_896 :
    b6tm_00bbb_odBoxOk 2
      ⟨3613, 3621, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_897 :
    b6tm_00bbb_odBoxOk 2
      ⟨3621, 3629, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_898 :
    b6tm_00bbb_odBoxOk 2
      ⟨3629, 3637, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_899 :
    b6tm_00bbb_odBoxOk 2
      ⟨3637, 3645, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_900 :
    b6tm_00bbb_odBoxOk 2
      ⟨3645, 3653, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_901 :
    b6tm_00bbb_odBoxOk 2
      ⟨3653, 3661, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_902 :
    b6tm_00bbb_odBoxOk 2
      ⟨3661, 3669, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_903 :
    b6tm_00bbb_odBoxOk 2
      ⟨3669, 3677, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_904 :
    b6tm_00bbb_odBoxOk 2
      ⟨3677, 3685, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_905 :
    b6tm_00bbb_odBoxOk 2
      ⟨3685, 3693, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_906 :
    b6tm_00bbb_odBoxOk 2
      ⟨3693, 3701, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_907 :
    b6tm_00bbb_odBoxOk 2
      ⟨3701, 3709, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_908 :
    b6tm_00bbb_odBoxOk 2
      ⟨3709, 3717, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_909 :
    b6tm_00bbb_odBoxOk 2
      ⟨3717, 3725, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_910 :
    b6tm_00bbb_odBoxOk 2
      ⟨3725, 3733, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_911 :
    b6tm_00bbb_odBoxOk 2
      ⟨3733, 3741, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_912 :
    b6tm_00bbb_odBoxOk 2
      ⟨3741, 3749, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_913 :
    b6tm_00bbb_odBoxOk 2
      ⟨3749, 3757, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_914 :
    b6tm_00bbb_odBoxOk 2
      ⟨3757, 3765, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_915 :
    b6tm_00bbb_odBoxOk 2
      ⟨3765, 3773, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_916 :
    b6tm_00bbb_odBoxOk 2
      ⟨3773, 3781, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_917 :
    b6tm_00bbb_odBoxOk 2
      ⟨3781, 3789, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_918 :
    b6tm_00bbb_odBoxOk 2
      ⟨3789, 3797, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_919 :
    b6tm_00bbb_odBoxOk 2
      ⟨3797, 3805, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_920 :
    b6tm_00bbb_odBoxOk 2
      ⟨3805, 3813, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_921 :
    b6tm_00bbb_odBoxOk 2
      ⟨3813, 3821, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_922 :
    b6tm_00bbb_odBoxOk 2
      ⟨3821, 3829, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_923 :
    b6tm_00bbb_odBoxOk 2
      ⟨3829, 3837, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_924 :
    b6tm_00bbb_odBoxOk 2
      ⟨3837, 3845, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_925 :
    b6tm_00bbb_odBoxOk 2
      ⟨3845, 3853, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_926 :
    b6tm_00bbb_odBoxOk 2
      ⟨3853, 3869, 256, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_927 :
    b6tm_00bbb_odBoxOk 2
      ⟨3869, 3885, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_928 :
    b6tm_00bbb_odBoxOk 2
      ⟨3885, 3901, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_929 :
    b6tm_00bbb_odBoxOk 2
      ⟨3901, 3917, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_930 :
    b6tm_00bbb_odBoxOk 2
      ⟨3917, 3933, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_931 :
    b6tm_00bbb_odBoxOk 2
      ⟨3933, 3949, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_932 :
    b6tm_00bbb_odBoxOk 2
      ⟨3949, 3965, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_933 :
    b6tm_00bbb_odBoxOk 2
      ⟨3965, 3981, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_934 :
    b6tm_00bbb_odBoxOk 2
      ⟨3981, 3997, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_935 :
    b6tm_00bbb_odBoxOk 2
      ⟨3997, 4013, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_936 :
    b6tm_00bbb_odBoxOk 2
      ⟨4013, 4029, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_937 :
    b6tm_00bbb_odBoxOk 2
      ⟨4029, 4045, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_938 :
    b6tm_00bbb_odBoxOk 2
      ⟨4045, 4061, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_939 :
    b6tm_00bbb_odBoxOk 2
      ⟨4061, 4077, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_940 :
    b6tm_00bbb_odBoxOk 2
      ⟨4077, 4093, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_941 :
    b6tm_00bbb_odBoxOk 2
      ⟨4093, 4109, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_942 :
    b6tm_00bbb_odBoxOk 2
      ⟨4109, 4125, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_943 :
    b6tm_00bbb_odBoxOk 2
      ⟨4125, 4141, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_944 :
    b6tm_00bbb_odBoxOk 2
      ⟨4141, 4157, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_945 :
    b6tm_00bbb_odBoxOk 2
      ⟨4157, 4173, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_946 :
    b6tm_00bbb_odBoxOk 2
      ⟨4173, 4189, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_947 :
    b6tm_00bbb_odBoxOk 2
      ⟨4189, 4205, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_948 :
    b6tm_00bbb_odBoxOk 2
      ⟨4205, 4221, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_949 :
    b6tm_00bbb_odBoxOk 2
      ⟨4221, 4237, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_950 :
    b6tm_00bbb_odBoxOk 2
      ⟨4237, 4253, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_951 :
    b6tm_00bbb_odBoxOk 2
      ⟨4253, 4269, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_952 :
    b6tm_00bbb_odBoxOk 2
      ⟨4269, 4285, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_953 :
    b6tm_00bbb_odBoxOk 2
      ⟨4285, 4301, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_954 :
    b6tm_00bbb_odBoxOk 2
      ⟨4301, 4317, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_955 :
    b6tm_00bbb_odBoxOk 2
      ⟨4317, 4333, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_956 :
    b6tm_00bbb_odBoxOk 2
      ⟨4333, 4349, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_957 :
    b6tm_00bbb_odBoxOk 2
      ⟨4349, 4365, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_958 :
    b6tm_00bbb_odBoxOk 2
      ⟨4365, 4381, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_959 :
    b6tm_00bbb_odBoxOk 2
      ⟨4381, 4397, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_960 :
    b6tm_00bbb_odBoxOk 2
      ⟨4397, 4413, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_961 :
    b6tm_00bbb_odBoxOk 2
      ⟨4413, 4429, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_962 :
    b6tm_00bbb_odBoxOk 2
      ⟨4429, 4445, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_963 :
    b6tm_00bbb_odBoxOk 2
      ⟨4445, 4461, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_964 :
    b6tm_00bbb_odBoxOk 2
      ⟨4461, 4477, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_965 :
    b6tm_00bbb_odBoxOk 2
      ⟨4477, 4493, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_966 :
    b6tm_00bbb_odBoxOk 2
      ⟨4493, 4509, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_967 :
    b6tm_00bbb_odBoxOk 2
      ⟨4509, 4525, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_968 :
    b6tm_00bbb_odBoxOk 2
      ⟨4525, 4541, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_969 :
    b6tm_00bbb_odBoxOk 2
      ⟨4541, 4557, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_970 :
    b6tm_00bbb_odBoxOk 2
      ⟨4557, 4589, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_971 :
    b6tm_00bbb_odBoxOk 2
      ⟨4589, 4621, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_972 :
    b6tm_00bbb_odBoxOk 2
      ⟨4621, 4653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_973 :
    b6tm_00bbb_odBoxOk 2
      ⟨4653, 4685, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_974 :
    b6tm_00bbb_odBoxOk 2
      ⟨4685, 4717, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_975 :
    b6tm_00bbb_odBoxOk 2
      ⟨4717, 4749, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_976 :
    b6tm_00bbb_odBoxOk 2
      ⟨4749, 4781, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_977 :
    b6tm_00bbb_odBoxOk 2
      ⟨4781, 4813, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_978 :
    b6tm_00bbb_odBoxOk 2
      ⟨4813, 4845, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_979 :
    b6tm_00bbb_odBoxOk 2
      ⟨4845, 4877, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_980 :
    b6tm_00bbb_odBoxOk 2
      ⟨4877, 4909, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_981 :
    b6tm_00bbb_odBoxOk 2
      ⟨4909, 4941, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_982 :
    b6tm_00bbb_odBoxOk 2
      ⟨4941, 4973, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_983 :
    b6tm_00bbb_odBoxOk 2
      ⟨4973, 5005, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_984 :
    b6tm_00bbb_odBoxOk 2
      ⟨5005, 5037, 256, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_985 :
    b6tm_00bbb_odBoxOk 2
      ⟨5037, 5069, 256, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_986 :
    b6tm_00bbb_odBoxOk 2
      ⟨5069, 5101, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_987 :
    b6tm_00bbb_odBoxOk 2
      ⟨5101, 5133, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_988 :
    b6tm_00bbb_odBoxOk 2
      ⟨5133, 5165, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_989 :
    b6tm_00bbb_odBoxOk 2
      ⟨5165, 5197, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_990 :
    b6tm_00bbb_odBoxOk 2
      ⟨5197, 5229, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_991 :
    b6tm_00bbb_odBoxOk 2
      ⟨5229, 5261, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_992 :
    b6tm_00bbb_odBoxOk 2
      ⟨5261, 5293, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_993 :
    b6tm_00bbb_odBoxOk 2
      ⟨5293, 5325, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_994 :
    b6tm_00bbb_odBoxOk 2
      ⟨5325, 5357, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_995 :
    b6tm_00bbb_odBoxOk 2
      ⟨5357, 5389, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_996 :
    b6tm_00bbb_odBoxOk 2
      ⟨5389, 5421, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_997 :
    b6tm_00bbb_odBoxOk 2
      ⟨5421, 5453, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_998 :
    b6tm_00bbb_odBoxOk 2
      ⟨5453, 5485, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_999 :
    b6tm_00bbb_odBoxOk 2
      ⟨5485, 5517, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1000 :
    b6tm_00bbb_odBoxOk 2
      ⟨5517, 5549, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1001 :
    b6tm_00bbb_odBoxOk 2
      ⟨5549, 5581, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1002 :
    b6tm_00bbb_odBoxOk 2
      ⟨5581, 5613, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1003 :
    b6tm_00bbb_odBoxOk 2
      ⟨5613, 5645, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1004 :
    b6tm_00bbb_odBoxOk 2
      ⟨5645, 5677, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1005 :
    b6tm_00bbb_odBoxOk 2
      ⟨5677, 5709, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1006 :
    b6tm_00bbb_odBoxOk 2
      ⟨5709, 5741, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1007 :
    b6tm_00bbb_odBoxOk 2
      ⟨5741, 5773, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1008 :
    b6tm_00bbb_odBoxOk 2
      ⟨5773, 5805, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1009 :
    b6tm_00bbb_odBoxOk 2
      ⟨5805, 5837, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1010 :
    b6tm_00bbb_odBoxOk 2
      ⟨5837, 5869, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1011 :
    b6tm_00bbb_odBoxOk 2
      ⟨5869, 5933, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1012 :
    b6tm_00bbb_odBoxOk 2
      ⟨5933, 5997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1013 :
    b6tm_00bbb_odBoxOk 2
      ⟨5997, 6061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1014 :
    b6tm_00bbb_odBoxOk 2
      ⟨6061, 6125, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1015 :
    b6tm_00bbb_odBoxOk 2
      ⟨6125, 6189, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1016 :
    b6tm_00bbb_odBoxOk 2
      ⟨6189, 6253, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1017 :
    b6tm_00bbb_odBoxOk 2
      ⟨6253, 6317, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1018 :
    b6tm_00bbb_odBoxOk 2
      ⟨6317, 6381, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1019 :
    b6tm_00bbb_odBoxOk 2
      ⟨6381, 6445, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1020 :
    b6tm_00bbb_odBoxOk 2
      ⟨6445, 6509, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1021 :
    b6tm_00bbb_odBoxOk 2
      ⟨6509, 6573, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1022 :
    b6tm_00bbb_odBoxOk 2
      ⟨6573, 6637, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1023 :
    b6tm_00bbb_odBoxOk 2
      ⟨6637, 6701, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1024 :
    b6tm_00bbb_odBoxOk 2
      ⟨6701, 6765, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1025 :
    b6tm_00bbb_odBoxOk 2
      ⟨6765, 6829, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1026 :
    b6tm_00bbb_odBoxOk 2
      ⟨6829, 6893, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1027 :
    b6tm_00bbb_odBoxOk 2
      ⟨6893, 6957, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1028 :
    b6tm_00bbb_odBoxOk 2
      ⟨6957, 7021, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1029 :
    b6tm_00bbb_odBoxOk 2
      ⟨7021, 7085, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1030 :
    b6tm_00bbb_odBoxOk 2
      ⟨7085, 7149, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1031 :
    b6tm_00bbb_odBoxOk 2
      ⟨7149, 7213, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1032 :
    b6tm_00bbb_odBoxOk 2
      ⟨7213, 7277, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1033 :
    b6tm_00bbb_odBoxOk 2
      ⟨7277, 7341, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1034 :
    b6tm_00bbb_odBoxOk 2
      ⟨7341, 7405, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1035 :
    b6tm_00bbb_odBoxOk 2
      ⟨7405, 7469, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1036 :
    b6tm_00bbb_odBoxOk 2
      ⟨7469, 7533, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1037 :
    b6tm_00bbb_odBoxOk 2
      ⟨7533, 7597, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1038 :
    b6tm_00bbb_odBoxOk 2
      ⟨7597, 7661, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1039 :
    b6tm_00bbb_odBoxOk 2
      ⟨7661, 7725, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1040 :
    b6tm_00bbb_odBoxOk 2
      ⟨7725, 7789, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1041 :
    b6tm_00bbb_odBoxOk 2
      ⟨7789, 7853, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1042 :
    b6tm_00bbb_odBoxOk 2
      ⟨7853, 7917, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1043 :
    b6tm_00bbb_odBoxOk 2
      ⟨7917, 7981, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1044 :
    b6tm_00bbb_odBoxOk 2
      ⟨7981, 8045, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1045 :
    b6tm_00bbb_odBoxOk 2
      ⟨8045, 8109, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1046 :
    b6tm_00bbb_odBoxOk 2
      ⟨8109, 8173, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1047 :
    b6tm_00bbb_odBoxOk 2
      ⟨8173, 8237, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1048 :
    b6tm_00bbb_odBoxOk 2
      ⟨8237, 8301, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1049 :
    b6tm_00bbb_odBoxOk 2
      ⟨8301, 8429, 256, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1050 :
    b6tm_00bbb_odBoxOk 2
      ⟨8429, 8557, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1051 :
    b6tm_00bbb_odBoxOk 2
      ⟨8557, 8685, 256, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1052 :
    b6tm_00bbb_odBoxOk 2
      ⟨8685, 8813, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1053 :
    b6tm_00bbb_odBoxOk 2
      ⟨8813, 8941, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1054 :
    b6tm_00bbb_odBoxOk 2
      ⟨8941, 9069, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1055 :
    b6tm_00bbb_odBoxOk 2
      ⟨9069, 9197, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1056 :
    b6tm_00bbb_odBoxOk 2
      ⟨9197, 9325, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1057 :
    b6tm_00bbb_odBoxOk 2
      ⟨9325, 9453, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1058 :
    b6tm_00bbb_odBoxOk 2
      ⟨9453, 9581, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1059 :
    b6tm_00bbb_odBoxOk 2
      ⟨9581, 9709, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1060 :
    b6tm_00bbb_odBoxOk 2
      ⟨9709, 9837, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1061 :
    b6tm_00bbb_odBoxOk 2
      ⟨9837, 9965, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1062 :
    b6tm_00bbb_odBoxOk 2
      ⟨9965, 10093, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1063 :
    b6tm_00bbb_odBoxOk 2
      ⟨10093, 10221, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1064 :
    b6tm_00bbb_odBoxOk 2
      ⟨10221, 10349, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1065 :
    b6tm_00bbb_odBoxOk 2
      ⟨10349, 10477, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1066 :
    b6tm_00bbb_odBoxOk 2
      ⟨10477, 10605, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1067 :
    b6tm_00bbb_odBoxOk 2
      ⟨10605, 10733, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1068 :
    b6tm_00bbb_odBoxOk 2
      ⟨10733, 10861, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1069 :
    b6tm_00bbb_odBoxOk 2
      ⟨10861, 10989, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1070 :
    b6tm_00bbb_odBoxOk 2
      ⟨10989, 11117, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1071 :
    b6tm_00bbb_odBoxOk 2
      ⟨11117, 11245, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1072 :
    b6tm_00bbb_odBoxOk 2
      ⟨11245, 11373, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1073 :
    b6tm_00bbb_odBoxOk 2
      ⟨11373, 11501, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1074 :
    b6tm_00bbb_odBoxOk 2
      ⟨11501, 11629, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1075 :
    b6tm_00bbb_odBoxOk 2
      ⟨11629, 11757, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1076 :
    b6tm_00bbb_odBoxOk 2
      ⟨11757, 11885, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1077 :
    b6tm_00bbb_odBoxOk 2
      ⟨11885, 12013, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1078 :
    b6tm_00bbb_odBoxOk 2
      ⟨12013, 12141, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1079 :
    b6tm_00bbb_odBoxOk 2
      ⟨12141, 12269, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1080 :
    b6tm_00bbb_odBoxOk 2
      ⟨12269, 12397, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1081 :
    b6tm_00bbb_odBoxOk 2
      ⟨12397, 12525, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1082 :
    b6tm_00bbb_odBoxOk 2
      ⟨12525, 12653, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1083 :
    b6tm_00bbb_odBoxOk 2
      ⟨12653, 12781, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1084 :
    b6tm_00bbb_odBoxOk 2
      ⟨12781, 12909, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1085 :
    b6tm_00bbb_odBoxOk 2
      ⟨12909, 13037, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1086 :
    b6tm_00bbb_odBoxOk 2
      ⟨13037, 13165, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1087 :
    b6tm_00bbb_odBoxOk 2
      ⟨13165, 13421, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1088 :
    b6tm_00bbb_odBoxOk 2
      ⟨13421, 13677, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1089 :
    b6tm_00bbb_odBoxOk 2
      ⟨13677, 13933, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1090 :
    b6tm_00bbb_odBoxOk 2
      ⟨13933, 14189, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1091 :
    b6tm_00bbb_odBoxOk 2
      ⟨14189, 14445, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1092 :
    b6tm_00bbb_odBoxOk 2
      ⟨14445, 14701, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1093 :
    b6tm_00bbb_odBoxOk 2
      ⟨14701, 14957, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1094 :
    b6tm_00bbb_odBoxOk 2
      ⟨29914, 30317, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_1095 :
    b6tm_00bbb_odBoxOk 2
      ⟨30317, 30720, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tm_00bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      502 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3 1 (b6tm_00bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_59 <|
  hr
private theorem b6tm_00bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      562 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      502 128 (b6tm_00bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_119 <|
  hr
private theorem b6tm_00bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      622 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      562 128 (b6tm_00bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_179 <|
  hr
private theorem b6tm_00bbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      682 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      622 128 (b6tm_00bbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_239 <|
  hr
private theorem b6tm_00bbb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      787 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      682 128 (b6tm_00bbb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_299 <|
  hr
private theorem b6tm_00bbb_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      866 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      787 128 (b6tm_00bbb_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_359 <|
  hr
private theorem b6tm_00bbb_od2_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      926 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      866 128 (b6tm_00bbb_od2_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_419 <|
  hr
private theorem b6tm_00bbb_od2_ok_s7 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      1965 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      926 128 (b6tm_00bbb_od2_boxes_c7 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_479 <|
  hr
private theorem b6tm_00bbb_od2_ok_s8 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2117 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      1965 256 (b6tm_00bbb_od2_boxes_c8 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_480 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_481 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_482 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_483 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_484 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_485 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_486 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_487 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_488 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_489 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_490 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_491 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_492 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_493 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_494 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_495 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_496 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_497 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_498 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_499 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_500 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_501 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_502 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_503 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_504 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_505 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_506 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_507 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_508 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_509 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_510 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_511 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_512 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_513 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_514 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_515 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_516 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_517 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_518 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_519 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_520 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_521 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_522 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_523 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_524 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_525 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_526 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_527 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_528 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_529 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_530 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_531 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_532 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_533 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_534 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_535 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_536 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_537 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_538 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_539 <|
  hr
private theorem b6tm_00bbb_od2_ok_s9 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2357 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2117 256 (b6tm_00bbb_od2_boxes_c9 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_540 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_541 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_542 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_543 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_544 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_545 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_546 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_547 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_548 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_549 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_550 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_551 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_552 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_553 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_554 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_555 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_556 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_557 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_558 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_559 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_560 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_561 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_562 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_563 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_564 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_565 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_566 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_567 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_568 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_569 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_570 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_571 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_572 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_573 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_574 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_575 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_576 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_577 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_578 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_579 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_580 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_581 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_582 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_583 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_584 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_585 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_586 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_587 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_588 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_589 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_590 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_591 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_592 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_593 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_594 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_595 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_596 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_597 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_598 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_599 <|
  hr
private theorem b6tm_00bbb_od2_ok_s10 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2597 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2357 256 (b6tm_00bbb_od2_boxes_c10 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_600 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_601 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_602 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_603 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_604 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_605 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_606 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_607 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_608 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_609 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_610 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_611 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_612 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_613 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_614 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_615 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_616 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_617 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_618 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_619 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_620 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_621 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_622 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_623 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_624 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_625 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_626 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_627 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_628 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_629 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_630 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_631 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_632 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_633 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_634 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_635 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_636 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_637 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_638 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_639 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_640 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_641 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_642 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_643 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_644 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_645 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_646 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_647 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_648 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_649 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_650 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_651 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_652 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_653 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_654 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_655 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_656 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_657 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_658 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_659 <|
  hr
private theorem b6tm_00bbb_od2_ok_s11 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2837 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2597 256 (b6tm_00bbb_od2_boxes_c11 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_660 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_661 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_662 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_663 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_664 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_665 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_666 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_667 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_668 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_669 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_670 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_671 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_672 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_673 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_674 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_675 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_676 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_677 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_678 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_679 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_680 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_681 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_682 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_683 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_684 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_685 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_686 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_687 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_688 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_689 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_690 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_691 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_692 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_693 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_694 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_695 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_696 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_697 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_698 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_699 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_700 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_701 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_702 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_703 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_704 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_705 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_706 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_707 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_708 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_709 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_710 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_711 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_712 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_713 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_714 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_715 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_716 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_717 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_718 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_719 <|
  hr
private theorem b6tm_00bbb_od2_ok_s12 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3077 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      2837 256 (b6tm_00bbb_od2_boxes_c12 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_720 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_721 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_722 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_723 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_724 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_725 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_726 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_727 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_728 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_729 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_730 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_731 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_732 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_733 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_734 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_735 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_736 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_737 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_738 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_739 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_740 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_741 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_742 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_743 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_744 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_745 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_746 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_747 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_748 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_749 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_750 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_751 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_752 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_753 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_754 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_755 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_756 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_757 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_758 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_759 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_760 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_761 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_762 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_763 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_764 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_765 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_766 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_767 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_768 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_769 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_770 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_771 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_772 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_773 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_774 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_775 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_776 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_777 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_778 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_779 <|
  hr
private theorem b6tm_00bbb_od2_ok_s13 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3317 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3077 256 (b6tm_00bbb_od2_boxes_c13 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_780 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_781 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_782 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_783 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_784 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_785 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_786 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_787 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_788 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_789 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_790 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_791 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_792 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_793 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_794 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_795 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_796 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_797 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_798 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_799 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_800 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_801 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_802 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_803 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_804 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_805 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_806 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_807 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_808 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_809 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_810 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_811 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_812 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_813 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_814 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_815 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_816 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_817 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_818 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_819 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_820 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_821 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_822 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_823 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_824 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_825 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_826 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_827 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_828 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_829 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_830 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_831 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_832 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_833 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_834 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_835 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_836 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_837 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_838 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_839 <|
  hr
private theorem b6tm_00bbb_od2_ok_s14 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3645 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3317 256 (b6tm_00bbb_od2_boxes_c14 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_840 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_841 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_842 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_843 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_844 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_845 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_846 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_847 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_848 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_849 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_850 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_851 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_852 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_853 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_854 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_855 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_856 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_857 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_858 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_859 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_860 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_861 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_862 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_863 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_864 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_865 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_866 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_867 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_868 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_869 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_870 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_871 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_872 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_873 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_874 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_875 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_876 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_877 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_878 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_879 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_880 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_881 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_882 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_883 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_884 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_885 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_886 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_887 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_888 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_889 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_890 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_891 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_892 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_893 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_894 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_895 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_896 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_897 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_898 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_899 <|
  hr
private theorem b6tm_00bbb_od2_ok_s15 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      4397 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3645 256 (b6tm_00bbb_od2_boxes_c15 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_900 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_901 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_902 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_903 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_904 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_905 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_906 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_907 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_908 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_909 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_910 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_911 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_912 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_913 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_914 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_915 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_916 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_917 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_918 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_919 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_920 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_921 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_922 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_923 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_924 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_925 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_926 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_927 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_928 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_929 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_930 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_931 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_932 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_933 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_934 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_935 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_936 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_937 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_938 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_939 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_940 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_941 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_942 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_943 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_944 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_945 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_946 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_947 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_948 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_949 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_950 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_951 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_952 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_953 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_954 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_955 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_956 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_957 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_958 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_959 <|
  hr
private theorem b6tm_00bbb_od2_ok_s16 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      6445 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      4397 256 (b6tm_00bbb_od2_boxes_c16 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_960 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_961 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_962 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_963 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_964 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_965 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_966 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_967 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_968 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_969 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_970 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_971 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_972 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_973 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_974 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_975 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_976 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_977 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_978 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_979 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_980 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_981 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_982 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_983 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_984 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_985 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_986 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_987 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_988 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_989 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_990 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_991 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_992 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_993 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_994 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_995 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_996 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_997 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_998 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_999 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1000 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1001 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1002 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1003 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1004 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1005 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1006 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1007 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1008 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1009 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1010 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1011 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1012 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1013 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1014 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1015 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1016 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1017 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1018 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1019 <|
  hr
private theorem b6tm_00bbb_od2_ok_s17 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      12269 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      6445 256 (b6tm_00bbb_od2_boxes_c17 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1020 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1021 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1022 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1023 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1024 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1025 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1026 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1027 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1028 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1029 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1030 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1031 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1032 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1033 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1034 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1035 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1036 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1037 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1038 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1039 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1040 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1041 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1042 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1043 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1044 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1045 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1046 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1047 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1048 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1049 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1050 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1051 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1052 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1053 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1054 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1055 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1056 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1057 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1058 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1059 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1060 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1061 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1062 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1063 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1064 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1065 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1066 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1067 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1068 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1069 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1070 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1071 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1072 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1073 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1074 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1075 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1076 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1077 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1078 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1079 <|
  hr
private theorem b6tm_00bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      12269 256 b6tm_00bbb_od2_boxes_c18 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1080 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1081 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1082 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1083 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1084 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1085 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1086 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1087 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1088 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1089 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1090 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1091 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1092 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1093 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1094 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tm_00bbb_od2_1095 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tm_00bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tm_00bbb_pPos b6tm_00bbb_pNeg b6tm_00bbb_pPosCol b6tm_00bbb_pNegCol
      82741 82748 223850 223860 160000 2
      60 1
      3 1 b6tm_00bbb_od2_boxes = true :=
  b6tm_00bbb_od2_ok_s0 <|
  b6tm_00bbb_od2_ok_s1 <|
  b6tm_00bbb_od2_ok_s2 <|
  b6tm_00bbb_od2_ok_s3 <|
  b6tm_00bbb_od2_ok_s4 <|
  b6tm_00bbb_od2_ok_s5 <|
  b6tm_00bbb_od2_ok_s6 <|
  b6tm_00bbb_od2_ok_s7 <|
  b6tm_00bbb_od2_ok_s8 <|
  b6tm_00bbb_od2_ok_s9 <|
  b6tm_00bbb_od2_ok_s10 <|
  b6tm_00bbb_od2_ok_s11 <|
  b6tm_00bbb_od2_ok_s12 <|
  b6tm_00bbb_od2_ok_s13 <|
  b6tm_00bbb_od2_ok_s14 <|
  b6tm_00bbb_od2_ok_s15 <|
  b6tm_00bbb_od2_ok_s16 <|
  b6tm_00bbb_od2_ok_s17 <|
  b6tm_00bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
