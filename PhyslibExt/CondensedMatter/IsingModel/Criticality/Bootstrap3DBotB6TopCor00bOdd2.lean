/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopCor00bCore

/-!
# Mixed Odd Chunk 2 for `[0.517044,0.517088]x[1.399938,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6tc_00b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tc_00b_od2_0 :
    b6tc_00b_odBoxOk 2
      ⟨48, 49, 16, 57, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1 :
    b6tc_00b_odBoxOk 2
      ⟨49, 50, 16, 57, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_2 :
    b6tc_00b_odBoxOk 2
      ⟨100, 101, 32, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_3 :
    b6tc_00b_odBoxOk 2
      ⟨101, 102, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_4 :
    b6tc_00b_odBoxOk 2
      ⟨102, 103, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_5 :
    b6tc_00b_odBoxOk 2
      ⟨103, 104, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_6 :
    b6tc_00b_odBoxOk 2
      ⟨104, 105, 32, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_7 :
    b6tc_00b_odBoxOk 2
      ⟨105, 106, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_8 :
    b6tc_00b_odBoxOk 2
      ⟨106, 107, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_9 :
    b6tc_00b_odBoxOk 2
      ⟨107, 108, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_10 :
    b6tc_00b_odBoxOk 2
      ⟨108, 109, 32, 57, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_11 :
    b6tc_00b_odBoxOk 2
      ⟨109, 110, 32, 57, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_12 :
    b6tc_00b_odBoxOk 2
      ⟨110, 111, 32, 57, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_13 :
    b6tc_00b_odBoxOk 2
      ⟨111, 112, 32, 57, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_14 :
    b6tc_00b_odBoxOk 2
      ⟨224, 225, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_15 :
    b6tc_00b_odBoxOk 2
      ⟨225, 226, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_16 :
    b6tc_00b_odBoxOk 2
      ⟨226, 227, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_17 :
    b6tc_00b_odBoxOk 2
      ⟨227, 228, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_18 :
    b6tc_00b_odBoxOk 2
      ⟨228, 229, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_19 :
    b6tc_00b_odBoxOk 2
      ⟨229, 230, 64, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_20 :
    b6tc_00b_odBoxOk 2
      ⟨230, 231, 64, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_21 :
    b6tc_00b_odBoxOk 2
      ⟨231, 232, 64, 57, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_22 :
    b6tc_00b_odBoxOk 2
      ⟨464, 465, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_23 :
    b6tc_00b_odBoxOk 2
      ⟨465, 466, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_24 :
    b6tc_00b_odBoxOk 2
      ⟨466, 467, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_25 :
    b6tc_00b_odBoxOk 2
      ⟨467, 468, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_26 :
    b6tc_00b_odBoxOk 2
      ⟨468, 469, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_27 :
    b6tc_00b_odBoxOk 2
      ⟨469, 470, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_28 :
    b6tc_00b_odBoxOk 2
      ⟨470, 471, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_29 :
    b6tc_00b_odBoxOk 2
      ⟨471, 472, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_30 :
    b6tc_00b_odBoxOk 2
      ⟨472, 473, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_31 :
    b6tc_00b_odBoxOk 2
      ⟨473, 474, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_32 :
    b6tc_00b_odBoxOk 2
      ⟨474, 475, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_33 :
    b6tc_00b_odBoxOk 2
      ⟨475, 476, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_34 :
    b6tc_00b_odBoxOk 2
      ⟨476, 477, 128, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_35 :
    b6tc_00b_odBoxOk 2
      ⟨477, 478, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_36 :
    b6tc_00b_odBoxOk 2
      ⟨478, 479, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_37 :
    b6tc_00b_odBoxOk 2
      ⟨479, 480, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_38 :
    b6tc_00b_odBoxOk 2
      ⟨480, 481, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_39 :
    b6tc_00b_odBoxOk 2
      ⟨481, 482, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_40 :
    b6tc_00b_odBoxOk 2
      ⟨482, 483, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_41 :
    b6tc_00b_odBoxOk 2
      ⟨483, 484, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_42 :
    b6tc_00b_odBoxOk 2
      ⟨484, 485, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_43 :
    b6tc_00b_odBoxOk 2
      ⟨485, 486, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_44 :
    b6tc_00b_odBoxOk 2
      ⟨486, 487, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_45 :
    b6tc_00b_odBoxOk 2
      ⟨487, 488, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_46 :
    b6tc_00b_odBoxOk 2
      ⟨488, 489, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_47 :
    b6tc_00b_odBoxOk 2
      ⟨489, 490, 128, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_48 :
    b6tc_00b_odBoxOk 2
      ⟨490, 491, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_49 :
    b6tc_00b_odBoxOk 2
      ⟨491, 492, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_50 :
    b6tc_00b_odBoxOk 2
      ⟨492, 493, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_51 :
    b6tc_00b_odBoxOk 2
      ⟨493, 494, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_52 :
    b6tc_00b_odBoxOk 2
      ⟨494, 495, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_53 :
    b6tc_00b_odBoxOk 2
      ⟨495, 496, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_54 :
    b6tc_00b_odBoxOk 2
      ⟨496, 497, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_55 :
    b6tc_00b_odBoxOk 2
      ⟨497, 498, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_56 :
    b6tc_00b_odBoxOk 2
      ⟨498, 499, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_57 :
    b6tc_00b_odBoxOk 2
      ⟨499, 500, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_58 :
    b6tc_00b_odBoxOk 2
      ⟨500, 501, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_59 :
    b6tc_00b_odBoxOk 2
      ⟨501, 502, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_60 :
    b6tc_00b_odBoxOk 2
      ⟨502, 503, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_61 :
    b6tc_00b_odBoxOk 2
      ⟨503, 504, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_62 :
    b6tc_00b_odBoxOk 2
      ⟨504, 505, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_63 :
    b6tc_00b_odBoxOk 2
      ⟨505, 506, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_64 :
    b6tc_00b_odBoxOk 2
      ⟨506, 507, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_65 :
    b6tc_00b_odBoxOk 2
      ⟨507, 508, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_66 :
    b6tc_00b_odBoxOk 2
      ⟨508, 509, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_67 :
    b6tc_00b_odBoxOk 2
      ⟨509, 510, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_68 :
    b6tc_00b_odBoxOk 2
      ⟨510, 511, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_69 :
    b6tc_00b_odBoxOk 2
      ⟨511, 512, 128, 57, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_70 :
    b6tc_00b_odBoxOk 2
      ⟨512, 513, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_71 :
    b6tc_00b_odBoxOk 2
      ⟨513, 514, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_72 :
    b6tc_00b_odBoxOk 2
      ⟨514, 515, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_73 :
    b6tc_00b_odBoxOk 2
      ⟨515, 516, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_74 :
    b6tc_00b_odBoxOk 2
      ⟨516, 517, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_75 :
    b6tc_00b_odBoxOk 2
      ⟨517, 518, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_76 :
    b6tc_00b_odBoxOk 2
      ⟨518, 519, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_77 :
    b6tc_00b_odBoxOk 2
      ⟨519, 520, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_78 :
    b6tc_00b_odBoxOk 2
      ⟨520, 521, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_79 :
    b6tc_00b_odBoxOk 2
      ⟨521, 522, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_80 :
    b6tc_00b_odBoxOk 2
      ⟨522, 523, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_81 :
    b6tc_00b_odBoxOk 2
      ⟨523, 524, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_82 :
    b6tc_00b_odBoxOk 2
      ⟨524, 525, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_83 :
    b6tc_00b_odBoxOk 2
      ⟨525, 526, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_84 :
    b6tc_00b_odBoxOk 2
      ⟨526, 527, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_85 :
    b6tc_00b_odBoxOk 2
      ⟨527, 528, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_86 :
    b6tc_00b_odBoxOk 2
      ⟨528, 529, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_87 :
    b6tc_00b_odBoxOk 2
      ⟨529, 530, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_88 :
    b6tc_00b_odBoxOk 2
      ⟨530, 531, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_89 :
    b6tc_00b_odBoxOk 2
      ⟨531, 532, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_90 :
    b6tc_00b_odBoxOk 2
      ⟨532, 533, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_91 :
    b6tc_00b_odBoxOk 2
      ⟨533, 534, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_92 :
    b6tc_00b_odBoxOk 2
      ⟨534, 535, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_93 :
    b6tc_00b_odBoxOk 2
      ⟨535, 536, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_94 :
    b6tc_00b_odBoxOk 2
      ⟨536, 537, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_95 :
    b6tc_00b_odBoxOk 2
      ⟨537, 538, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_96 :
    b6tc_00b_odBoxOk 2
      ⟨538, 539, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_97 :
    b6tc_00b_odBoxOk 2
      ⟨539, 540, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_98 :
    b6tc_00b_odBoxOk 2
      ⟨540, 541, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_99 :
    b6tc_00b_odBoxOk 2
      ⟨541, 542, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_100 :
    b6tc_00b_odBoxOk 2
      ⟨542, 543, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_101 :
    b6tc_00b_odBoxOk 2
      ⟨543, 544, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_102 :
    b6tc_00b_odBoxOk 2
      ⟨544, 545, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_103 :
    b6tc_00b_odBoxOk 2
      ⟨545, 546, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_104 :
    b6tc_00b_odBoxOk 2
      ⟨546, 547, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_105 :
    b6tc_00b_odBoxOk 2
      ⟨547, 548, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_106 :
    b6tc_00b_odBoxOk 2
      ⟨548, 549, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_107 :
    b6tc_00b_odBoxOk 2
      ⟨549, 550, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_108 :
    b6tc_00b_odBoxOk 2
      ⟨550, 551, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_109 :
    b6tc_00b_odBoxOk 2
      ⟨551, 552, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_110 :
    b6tc_00b_odBoxOk 2
      ⟨552, 553, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_111 :
    b6tc_00b_odBoxOk 2
      ⟨553, 554, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_112 :
    b6tc_00b_odBoxOk 2
      ⟨554, 555, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_113 :
    b6tc_00b_odBoxOk 2
      ⟨555, 556, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_114 :
    b6tc_00b_odBoxOk 2
      ⟨556, 557, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_115 :
    b6tc_00b_odBoxOk 2
      ⟨557, 558, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_116 :
    b6tc_00b_odBoxOk 2
      ⟨558, 559, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_117 :
    b6tc_00b_odBoxOk 2
      ⟨559, 560, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_118 :
    b6tc_00b_odBoxOk 2
      ⟨560, 561, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_119 :
    b6tc_00b_odBoxOk 2
      ⟨561, 562, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_120 :
    b6tc_00b_odBoxOk 2
      ⟨562, 563, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_121 :
    b6tc_00b_odBoxOk 2
      ⟨563, 564, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_122 :
    b6tc_00b_odBoxOk 2
      ⟨564, 565, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_123 :
    b6tc_00b_odBoxOk 2
      ⟨565, 566, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_124 :
    b6tc_00b_odBoxOk 2
      ⟨566, 567, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_125 :
    b6tc_00b_odBoxOk 2
      ⟨567, 568, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_126 :
    b6tc_00b_odBoxOk 2
      ⟨568, 569, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_127 :
    b6tc_00b_odBoxOk 2
      ⟨569, 570, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_128 :
    b6tc_00b_odBoxOk 2
      ⟨570, 571, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_129 :
    b6tc_00b_odBoxOk 2
      ⟨571, 572, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_130 :
    b6tc_00b_odBoxOk 2
      ⟨572, 573, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_131 :
    b6tc_00b_odBoxOk 2
      ⟨573, 574, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_132 :
    b6tc_00b_odBoxOk 2
      ⟨574, 575, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_133 :
    b6tc_00b_odBoxOk 2
      ⟨575, 576, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_134 :
    b6tc_00b_odBoxOk 2
      ⟨576, 577, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_135 :
    b6tc_00b_odBoxOk 2
      ⟨577, 578, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_136 :
    b6tc_00b_odBoxOk 2
      ⟨578, 579, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_137 :
    b6tc_00b_odBoxOk 2
      ⟨579, 580, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_138 :
    b6tc_00b_odBoxOk 2
      ⟨580, 581, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_139 :
    b6tc_00b_odBoxOk 2
      ⟨581, 582, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_140 :
    b6tc_00b_odBoxOk 2
      ⟨582, 583, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_141 :
    b6tc_00b_odBoxOk 2
      ⟨583, 584, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_142 :
    b6tc_00b_odBoxOk 2
      ⟨584, 585, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_143 :
    b6tc_00b_odBoxOk 2
      ⟨585, 586, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_144 :
    b6tc_00b_odBoxOk 2
      ⟨586, 587, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_145 :
    b6tc_00b_odBoxOk 2
      ⟨587, 588, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_146 :
    b6tc_00b_odBoxOk 2
      ⟨588, 589, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_147 :
    b6tc_00b_odBoxOk 2
      ⟨589, 590, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_148 :
    b6tc_00b_odBoxOk 2
      ⟨590, 591, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_149 :
    b6tc_00b_odBoxOk 2
      ⟨591, 592, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_150 :
    b6tc_00b_odBoxOk 2
      ⟨592, 593, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_151 :
    b6tc_00b_odBoxOk 2
      ⟨593, 594, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_152 :
    b6tc_00b_odBoxOk 2
      ⟨594, 595, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_153 :
    b6tc_00b_odBoxOk 2
      ⟨595, 596, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_154 :
    b6tc_00b_odBoxOk 2
      ⟨596, 597, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_155 :
    b6tc_00b_odBoxOk 2
      ⟨597, 598, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_156 :
    b6tc_00b_odBoxOk 2
      ⟨598, 599, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_157 :
    b6tc_00b_odBoxOk 2
      ⟨599, 600, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_158 :
    b6tc_00b_odBoxOk 2
      ⟨600, 601, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_159 :
    b6tc_00b_odBoxOk 2
      ⟨601, 602, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_160 :
    b6tc_00b_odBoxOk 2
      ⟨602, 603, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_161 :
    b6tc_00b_odBoxOk 2
      ⟨603, 604, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_162 :
    b6tc_00b_odBoxOk 2
      ⟨604, 605, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_163 :
    b6tc_00b_odBoxOk 2
      ⟨605, 606, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_164 :
    b6tc_00b_odBoxOk 2
      ⟨606, 607, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_165 :
    b6tc_00b_odBoxOk 2
      ⟨607, 608, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_166 :
    b6tc_00b_odBoxOk 2
      ⟨608, 609, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_167 :
    b6tc_00b_odBoxOk 2
      ⟨609, 610, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_168 :
    b6tc_00b_odBoxOk 2
      ⟨610, 611, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_169 :
    b6tc_00b_odBoxOk 2
      ⟨611, 612, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_170 :
    b6tc_00b_odBoxOk 2
      ⟨612, 613, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_171 :
    b6tc_00b_odBoxOk 2
      ⟨613, 614, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_172 :
    b6tc_00b_odBoxOk 2
      ⟨614, 615, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_173 :
    b6tc_00b_odBoxOk 2
      ⟨615, 616, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_174 :
    b6tc_00b_odBoxOk 2
      ⟨616, 617, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_175 :
    b6tc_00b_odBoxOk 2
      ⟨617, 618, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_176 :
    b6tc_00b_odBoxOk 2
      ⟨618, 619, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_177 :
    b6tc_00b_odBoxOk 2
      ⟨619, 620, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_178 :
    b6tc_00b_odBoxOk 2
      ⟨620, 621, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_179 :
    b6tc_00b_odBoxOk 2
      ⟨621, 622, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_180 :
    b6tc_00b_odBoxOk 2
      ⟨622, 623, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_181 :
    b6tc_00b_odBoxOk 2
      ⟨623, 624, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_182 :
    b6tc_00b_odBoxOk 2
      ⟨624, 625, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_183 :
    b6tc_00b_odBoxOk 2
      ⟨625, 626, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_184 :
    b6tc_00b_odBoxOk 2
      ⟨626, 627, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_185 :
    b6tc_00b_odBoxOk 2
      ⟨627, 628, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_186 :
    b6tc_00b_odBoxOk 2
      ⟨628, 629, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_187 :
    b6tc_00b_odBoxOk 2
      ⟨629, 630, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_188 :
    b6tc_00b_odBoxOk 2
      ⟨630, 631, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_189 :
    b6tc_00b_odBoxOk 2
      ⟨631, 632, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_190 :
    b6tc_00b_odBoxOk 2
      ⟨632, 633, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_191 :
    b6tc_00b_odBoxOk 2
      ⟨633, 634, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_192 :
    b6tc_00b_odBoxOk 2
      ⟨634, 635, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_193 :
    b6tc_00b_odBoxOk 2
      ⟨635, 636, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_194 :
    b6tc_00b_odBoxOk 2
      ⟨636, 637, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_195 :
    b6tc_00b_odBoxOk 2
      ⟨637, 638, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_196 :
    b6tc_00b_odBoxOk 2
      ⟨638, 639, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_197 :
    b6tc_00b_odBoxOk 2
      ⟨639, 640, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_198 :
    b6tc_00b_odBoxOk 2
      ⟨640, 641, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_199 :
    b6tc_00b_odBoxOk 2
      ⟨641, 642, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_200 :
    b6tc_00b_odBoxOk 2
      ⟨642, 643, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_201 :
    b6tc_00b_odBoxOk 2
      ⟨643, 644, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_202 :
    b6tc_00b_odBoxOk 2
      ⟨644, 645, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_203 :
    b6tc_00b_odBoxOk 2
      ⟨645, 646, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_204 :
    b6tc_00b_odBoxOk 2
      ⟨646, 647, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_205 :
    b6tc_00b_odBoxOk 2
      ⟨647, 648, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_206 :
    b6tc_00b_odBoxOk 2
      ⟨648, 649, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_207 :
    b6tc_00b_odBoxOk 2
      ⟨649, 650, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_208 :
    b6tc_00b_odBoxOk 2
      ⟨650, 651, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_209 :
    b6tc_00b_odBoxOk 2
      ⟨651, 652, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_210 :
    b6tc_00b_odBoxOk 2
      ⟨652, 653, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_211 :
    b6tc_00b_odBoxOk 2
      ⟨653, 654, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_212 :
    b6tc_00b_odBoxOk 2
      ⟨654, 655, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_213 :
    b6tc_00b_odBoxOk 2
      ⟨655, 656, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_214 :
    b6tc_00b_odBoxOk 2
      ⟨656, 657, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_215 :
    b6tc_00b_odBoxOk 2
      ⟨657, 658, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_216 :
    b6tc_00b_odBoxOk 2
      ⟨658, 659, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_217 :
    b6tc_00b_odBoxOk 2
      ⟨659, 660, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_218 :
    b6tc_00b_odBoxOk 2
      ⟨660, 661, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_219 :
    b6tc_00b_odBoxOk 2
      ⟨661, 662, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_220 :
    b6tc_00b_odBoxOk 2
      ⟨662, 663, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_221 :
    b6tc_00b_odBoxOk 2
      ⟨663, 664, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_222 :
    b6tc_00b_odBoxOk 2
      ⟨664, 665, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_223 :
    b6tc_00b_odBoxOk 2
      ⟨665, 666, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_224 :
    b6tc_00b_odBoxOk 2
      ⟨666, 667, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_225 :
    b6tc_00b_odBoxOk 2
      ⟨667, 668, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_226 :
    b6tc_00b_odBoxOk 2
      ⟨668, 669, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_227 :
    b6tc_00b_odBoxOk 2
      ⟨669, 670, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_228 :
    b6tc_00b_odBoxOk 2
      ⟨670, 671, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_229 :
    b6tc_00b_odBoxOk 2
      ⟨671, 672, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_230 :
    b6tc_00b_odBoxOk 2
      ⟨672, 673, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_231 :
    b6tc_00b_odBoxOk 2
      ⟨673, 674, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_232 :
    b6tc_00b_odBoxOk 2
      ⟨674, 675, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_233 :
    b6tc_00b_odBoxOk 2
      ⟨675, 676, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_234 :
    b6tc_00b_odBoxOk 2
      ⟨676, 677, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_235 :
    b6tc_00b_odBoxOk 2
      ⟨677, 678, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_236 :
    b6tc_00b_odBoxOk 2
      ⟨678, 679, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_237 :
    b6tc_00b_odBoxOk 2
      ⟨679, 680, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_238 :
    b6tc_00b_odBoxOk 2
      ⟨680, 681, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_239 :
    b6tc_00b_odBoxOk 2
      ⟨681, 682, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_240 :
    b6tc_00b_odBoxOk 2
      ⟨682, 683, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_241 :
    b6tc_00b_odBoxOk 2
      ⟨683, 684, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_242 :
    b6tc_00b_odBoxOk 2
      ⟨684, 685, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_243 :
    b6tc_00b_odBoxOk 2
      ⟨685, 686, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_244 :
    b6tc_00b_odBoxOk 2
      ⟨686, 687, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_245 :
    b6tc_00b_odBoxOk 2
      ⟨687, 688, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_246 :
    b6tc_00b_odBoxOk 2
      ⟨688, 689, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_247 :
    b6tc_00b_odBoxOk 2
      ⟨689, 690, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_248 :
    b6tc_00b_odBoxOk 2
      ⟨690, 691, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_249 :
    b6tc_00b_odBoxOk 2
      ⟨691, 692, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_250 :
    b6tc_00b_odBoxOk 2
      ⟨692, 693, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_251 :
    b6tc_00b_odBoxOk 2
      ⟨693, 694, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_252 :
    b6tc_00b_odBoxOk 2
      ⟨347, 348, 64, 55, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_253 :
    b6tc_00b_odBoxOk 2
      ⟨348, 349, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_254 :
    b6tc_00b_odBoxOk 2
      ⟨349, 350, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_255 :
    b6tc_00b_odBoxOk 2
      ⟨350, 351, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_256 :
    b6tc_00b_odBoxOk 2
      ⟨351, 352, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_257 :
    b6tc_00b_odBoxOk 2
      ⟨352, 353, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_258 :
    b6tc_00b_odBoxOk 2
      ⟨353, 354, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_259 :
    b6tc_00b_odBoxOk 2
      ⟨354, 355, 64, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_260 :
    b6tc_00b_odBoxOk 2
      ⟨355, 356, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_261 :
    b6tc_00b_odBoxOk 2
      ⟨356, 357, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_262 :
    b6tc_00b_odBoxOk 2
      ⟨357, 358, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_263 :
    b6tc_00b_odBoxOk 2
      ⟨358, 359, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_264 :
    b6tc_00b_odBoxOk 2
      ⟨359, 360, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_265 :
    b6tc_00b_odBoxOk 2
      ⟨360, 361, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_266 :
    b6tc_00b_odBoxOk 2
      ⟨361, 362, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_267 :
    b6tc_00b_odBoxOk 2
      ⟨362, 363, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_268 :
    b6tc_00b_odBoxOk 2
      ⟨363, 364, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_269 :
    b6tc_00b_odBoxOk 2
      ⟨364, 365, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_270 :
    b6tc_00b_odBoxOk 2
      ⟨365, 366, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_271 :
    b6tc_00b_odBoxOk 2
      ⟨366, 367, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_272 :
    b6tc_00b_odBoxOk 2
      ⟨367, 368, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_273 :
    b6tc_00b_odBoxOk 2
      ⟨368, 369, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_274 :
    b6tc_00b_odBoxOk 2
      ⟨369, 370, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_275 :
    b6tc_00b_odBoxOk 2
      ⟨370, 371, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_276 :
    b6tc_00b_odBoxOk 2
      ⟨371, 372, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_277 :
    b6tc_00b_odBoxOk 2
      ⟨372, 373, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_278 :
    b6tc_00b_odBoxOk 2
      ⟨373, 374, 64, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_279 :
    b6tc_00b_odBoxOk 2
      ⟨374, 375, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_280 :
    b6tc_00b_odBoxOk 2
      ⟨375, 376, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_281 :
    b6tc_00b_odBoxOk 2
      ⟨376, 377, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_282 :
    b6tc_00b_odBoxOk 2
      ⟨377, 378, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_283 :
    b6tc_00b_odBoxOk 2
      ⟨378, 379, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_284 :
    b6tc_00b_odBoxOk 2
      ⟨379, 380, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_285 :
    b6tc_00b_odBoxOk 2
      ⟨380, 381, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_286 :
    b6tc_00b_odBoxOk 2
      ⟨381, 382, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_287 :
    b6tc_00b_odBoxOk 2
      ⟨382, 383, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_288 :
    b6tc_00b_odBoxOk 2
      ⟨383, 384, 64, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_289 :
    b6tc_00b_odBoxOk 2
      ⟨384, 385, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_290 :
    b6tc_00b_odBoxOk 2
      ⟨385, 386, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_291 :
    b6tc_00b_odBoxOk 2
      ⟨386, 387, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_292 :
    b6tc_00b_odBoxOk 2
      ⟨387, 388, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_293 :
    b6tc_00b_odBoxOk 2
      ⟨388, 389, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_294 :
    b6tc_00b_odBoxOk 2
      ⟨389, 390, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_295 :
    b6tc_00b_odBoxOk 2
      ⟨390, 391, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_296 :
    b6tc_00b_odBoxOk 2
      ⟨391, 392, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_297 :
    b6tc_00b_odBoxOk 2
      ⟨392, 393, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_298 :
    b6tc_00b_odBoxOk 2
      ⟨393, 394, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_299 :
    b6tc_00b_odBoxOk 2
      ⟨394, 395, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_300 :
    b6tc_00b_odBoxOk 2
      ⟨395, 396, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_301 :
    b6tc_00b_odBoxOk 2
      ⟨396, 397, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_302 :
    b6tc_00b_odBoxOk 2
      ⟨397, 398, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_303 :
    b6tc_00b_odBoxOk 2
      ⟨398, 399, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_304 :
    b6tc_00b_odBoxOk 2
      ⟨399, 400, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_305 :
    b6tc_00b_odBoxOk 2
      ⟨400, 401, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_306 :
    b6tc_00b_odBoxOk 2
      ⟨401, 402, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_307 :
    b6tc_00b_odBoxOk 2
      ⟨402, 403, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_308 :
    b6tc_00b_odBoxOk 2
      ⟨403, 404, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_309 :
    b6tc_00b_odBoxOk 2
      ⟨404, 405, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_310 :
    b6tc_00b_odBoxOk 2
      ⟨405, 406, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_311 :
    b6tc_00b_odBoxOk 2
      ⟨406, 407, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_312 :
    b6tc_00b_odBoxOk 2
      ⟨407, 408, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_313 :
    b6tc_00b_odBoxOk 2
      ⟨408, 409, 64, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_314 :
    b6tc_00b_odBoxOk 2
      ⟨409, 410, 64, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_315 :
    b6tc_00b_odBoxOk 2
      ⟨410, 411, 64, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_316 :
    b6tc_00b_odBoxOk 2
      ⟨411, 412, 64, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_317 :
    b6tc_00b_odBoxOk 2
      ⟨824, 825, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_318 :
    b6tc_00b_odBoxOk 2
      ⟨825, 826, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_319 :
    b6tc_00b_odBoxOk 2
      ⟨826, 827, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_320 :
    b6tc_00b_odBoxOk 2
      ⟨827, 828, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_321 :
    b6tc_00b_odBoxOk 2
      ⟨828, 829, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_322 :
    b6tc_00b_odBoxOk 2
      ⟨829, 830, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_323 :
    b6tc_00b_odBoxOk 2
      ⟨830, 831, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_324 :
    b6tc_00b_odBoxOk 2
      ⟨831, 832, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_325 :
    b6tc_00b_odBoxOk 2
      ⟨832, 833, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_326 :
    b6tc_00b_odBoxOk 2
      ⟨833, 834, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_327 :
    b6tc_00b_odBoxOk 2
      ⟨834, 835, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_328 :
    b6tc_00b_odBoxOk 2
      ⟨835, 836, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_329 :
    b6tc_00b_odBoxOk 2
      ⟨836, 837, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_330 :
    b6tc_00b_odBoxOk 2
      ⟨837, 838, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_331 :
    b6tc_00b_odBoxOk 2
      ⟨838, 839, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_332 :
    b6tc_00b_odBoxOk 2
      ⟨839, 840, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_333 :
    b6tc_00b_odBoxOk 2
      ⟨840, 841, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_334 :
    b6tc_00b_odBoxOk 2
      ⟨841, 842, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_335 :
    b6tc_00b_odBoxOk 2
      ⟨842, 843, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_336 :
    b6tc_00b_odBoxOk 2
      ⟨843, 844, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_337 :
    b6tc_00b_odBoxOk 2
      ⟨844, 845, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_338 :
    b6tc_00b_odBoxOk 2
      ⟨845, 846, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_339 :
    b6tc_00b_odBoxOk 2
      ⟨846, 847, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_340 :
    b6tc_00b_odBoxOk 2
      ⟨847, 848, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_341 :
    b6tc_00b_odBoxOk 2
      ⟨848, 849, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_342 :
    b6tc_00b_odBoxOk 2
      ⟨849, 850, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_343 :
    b6tc_00b_odBoxOk 2
      ⟨850, 851, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_344 :
    b6tc_00b_odBoxOk 2
      ⟨851, 852, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_345 :
    b6tc_00b_odBoxOk 2
      ⟨852, 853, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_346 :
    b6tc_00b_odBoxOk 2
      ⟨853, 854, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_347 :
    b6tc_00b_odBoxOk 2
      ⟨854, 855, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_348 :
    b6tc_00b_odBoxOk 2
      ⟨855, 856, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_349 :
    b6tc_00b_odBoxOk 2
      ⟨856, 857, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_350 :
    b6tc_00b_odBoxOk 2
      ⟨857, 858, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_351 :
    b6tc_00b_odBoxOk 2
      ⟨858, 859, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_352 :
    b6tc_00b_odBoxOk 2
      ⟨859, 860, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_353 :
    b6tc_00b_odBoxOk 2
      ⟨860, 861, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_354 :
    b6tc_00b_odBoxOk 2
      ⟨861, 862, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_355 :
    b6tc_00b_odBoxOk 2
      ⟨862, 863, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_356 :
    b6tc_00b_odBoxOk 2
      ⟨863, 864, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_357 :
    b6tc_00b_odBoxOk 2
      ⟨864, 865, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_358 :
    b6tc_00b_odBoxOk 2
      ⟨865, 866, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_359 :
    b6tc_00b_odBoxOk 2
      ⟨866, 867, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_360 :
    b6tc_00b_odBoxOk 2
      ⟨867, 868, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_361 :
    b6tc_00b_odBoxOk 2
      ⟨868, 869, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_362 :
    b6tc_00b_odBoxOk 2
      ⟨869, 870, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_363 :
    b6tc_00b_odBoxOk 2
      ⟨870, 871, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_364 :
    b6tc_00b_odBoxOk 2
      ⟨871, 872, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_365 :
    b6tc_00b_odBoxOk 2
      ⟨872, 873, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_366 :
    b6tc_00b_odBoxOk 2
      ⟨873, 874, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_367 :
    b6tc_00b_odBoxOk 2
      ⟨874, 875, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_368 :
    b6tc_00b_odBoxOk 2
      ⟨875, 876, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_369 :
    b6tc_00b_odBoxOk 2
      ⟨876, 877, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_370 :
    b6tc_00b_odBoxOk 2
      ⟨877, 878, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_371 :
    b6tc_00b_odBoxOk 2
      ⟨878, 879, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_372 :
    b6tc_00b_odBoxOk 2
      ⟨879, 880, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_373 :
    b6tc_00b_odBoxOk 2
      ⟨880, 881, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_374 :
    b6tc_00b_odBoxOk 2
      ⟨881, 882, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_375 :
    b6tc_00b_odBoxOk 2
      ⟨882, 883, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_376 :
    b6tc_00b_odBoxOk 2
      ⟨883, 884, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_377 :
    b6tc_00b_odBoxOk 2
      ⟨884, 885, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_378 :
    b6tc_00b_odBoxOk 2
      ⟨885, 886, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_379 :
    b6tc_00b_odBoxOk 2
      ⟨886, 887, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_380 :
    b6tc_00b_odBoxOk 2
      ⟨887, 888, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_381 :
    b6tc_00b_odBoxOk 2
      ⟨888, 889, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_382 :
    b6tc_00b_odBoxOk 2
      ⟨889, 890, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_383 :
    b6tc_00b_odBoxOk 2
      ⟨890, 891, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_384 :
    b6tc_00b_odBoxOk 2
      ⟨891, 892, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_385 :
    b6tc_00b_odBoxOk 2
      ⟨892, 893, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_386 :
    b6tc_00b_odBoxOk 2
      ⟨893, 894, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_387 :
    b6tc_00b_odBoxOk 2
      ⟨894, 895, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_388 :
    b6tc_00b_odBoxOk 2
      ⟨895, 896, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_389 :
    b6tc_00b_odBoxOk 2
      ⟨896, 897, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_390 :
    b6tc_00b_odBoxOk 2
      ⟨897, 898, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_391 :
    b6tc_00b_odBoxOk 2
      ⟨898, 899, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_392 :
    b6tc_00b_odBoxOk 2
      ⟨899, 900, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_393 :
    b6tc_00b_odBoxOk 2
      ⟨900, 901, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_394 :
    b6tc_00b_odBoxOk 2
      ⟨901, 902, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_395 :
    b6tc_00b_odBoxOk 2
      ⟨902, 903, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_396 :
    b6tc_00b_odBoxOk 2
      ⟨903, 904, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_397 :
    b6tc_00b_odBoxOk 2
      ⟨904, 905, 128, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_398 :
    b6tc_00b_odBoxOk 2
      ⟨905, 906, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_399 :
    b6tc_00b_odBoxOk 2
      ⟨906, 907, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_400 :
    b6tc_00b_odBoxOk 2
      ⟨907, 908, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_401 :
    b6tc_00b_odBoxOk 2
      ⟨908, 909, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_402 :
    b6tc_00b_odBoxOk 2
      ⟨909, 910, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_403 :
    b6tc_00b_odBoxOk 2
      ⟨910, 911, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_404 :
    b6tc_00b_odBoxOk 2
      ⟨911, 912, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_405 :
    b6tc_00b_odBoxOk 2
      ⟨912, 913, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_406 :
    b6tc_00b_odBoxOk 2
      ⟨913, 914, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_407 :
    b6tc_00b_odBoxOk 2
      ⟨914, 915, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_408 :
    b6tc_00b_odBoxOk 2
      ⟨915, 916, 128, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_409 :
    b6tc_00b_odBoxOk 2
      ⟨916, 917, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_410 :
    b6tc_00b_odBoxOk 2
      ⟨917, 918, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_411 :
    b6tc_00b_odBoxOk 2
      ⟨918, 919, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_412 :
    b6tc_00b_odBoxOk 2
      ⟨919, 920, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_413 :
    b6tc_00b_odBoxOk 2
      ⟨920, 921, 128, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_414 :
    b6tc_00b_odBoxOk 2
      ⟨921, 922, 128, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_415 :
    b6tc_00b_odBoxOk 2
      ⟨922, 923, 128, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_416 :
    b6tc_00b_odBoxOk 2
      ⟨1846, 1847, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_417 :
    b6tc_00b_odBoxOk 2
      ⟨1847, 1848, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_418 :
    b6tc_00b_odBoxOk 2
      ⟨1848, 1849, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_419 :
    b6tc_00b_odBoxOk 2
      ⟨1849, 1850, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_420 :
    b6tc_00b_odBoxOk 2
      ⟨1850, 1851, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_421 :
    b6tc_00b_odBoxOk 2
      ⟨1851, 1852, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_422 :
    b6tc_00b_odBoxOk 2
      ⟨1852, 1853, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_423 :
    b6tc_00b_odBoxOk 2
      ⟨1853, 1854, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_424 :
    b6tc_00b_odBoxOk 2
      ⟨1854, 1855, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_425 :
    b6tc_00b_odBoxOk 2
      ⟨1855, 1856, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_426 :
    b6tc_00b_odBoxOk 2
      ⟨1856, 1857, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_427 :
    b6tc_00b_odBoxOk 2
      ⟨1857, 1858, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_428 :
    b6tc_00b_odBoxOk 2
      ⟨1858, 1859, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_429 :
    b6tc_00b_odBoxOk 2
      ⟨1859, 1860, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_430 :
    b6tc_00b_odBoxOk 2
      ⟨1860, 1861, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_431 :
    b6tc_00b_odBoxOk 2
      ⟨1861, 1862, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_432 :
    b6tc_00b_odBoxOk 2
      ⟨1862, 1863, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_433 :
    b6tc_00b_odBoxOk 2
      ⟨1863, 1864, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_434 :
    b6tc_00b_odBoxOk 2
      ⟨1864, 1865, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_435 :
    b6tc_00b_odBoxOk 2
      ⟨1865, 1866, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_436 :
    b6tc_00b_odBoxOk 2
      ⟨1866, 1867, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_437 :
    b6tc_00b_odBoxOk 2
      ⟨1867, 1868, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_438 :
    b6tc_00b_odBoxOk 2
      ⟨1868, 1869, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_439 :
    b6tc_00b_odBoxOk 2
      ⟨1869, 1870, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_440 :
    b6tc_00b_odBoxOk 2
      ⟨1870, 1871, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_441 :
    b6tc_00b_odBoxOk 2
      ⟨1871, 1872, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_442 :
    b6tc_00b_odBoxOk 2
      ⟨1872, 1873, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_443 :
    b6tc_00b_odBoxOk 2
      ⟨1873, 1874, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_444 :
    b6tc_00b_odBoxOk 2
      ⟨1874, 1875, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_445 :
    b6tc_00b_odBoxOk 2
      ⟨1875, 1876, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_446 :
    b6tc_00b_odBoxOk 2
      ⟨1876, 1877, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_447 :
    b6tc_00b_odBoxOk 2
      ⟨1877, 1878, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_448 :
    b6tc_00b_odBoxOk 2
      ⟨1878, 1879, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_449 :
    b6tc_00b_odBoxOk 2
      ⟨1879, 1880, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_450 :
    b6tc_00b_odBoxOk 2
      ⟨1880, 1881, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_451 :
    b6tc_00b_odBoxOk 2
      ⟨1881, 1882, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_452 :
    b6tc_00b_odBoxOk 2
      ⟨1882, 1883, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_453 :
    b6tc_00b_odBoxOk 2
      ⟨1883, 1884, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_454 :
    b6tc_00b_odBoxOk 2
      ⟨1884, 1885, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_455 :
    b6tc_00b_odBoxOk 2
      ⟨1885, 1886, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_456 :
    b6tc_00b_odBoxOk 2
      ⟨1886, 1887, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_457 :
    b6tc_00b_odBoxOk 2
      ⟨1887, 1888, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_458 :
    b6tc_00b_odBoxOk 2
      ⟨1888, 1889, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_459 :
    b6tc_00b_odBoxOk 2
      ⟨1889, 1890, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_460 :
    b6tc_00b_odBoxOk 2
      ⟨1890, 1891, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_461 :
    b6tc_00b_odBoxOk 2
      ⟨1891, 1892, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_462 :
    b6tc_00b_odBoxOk 2
      ⟨1892, 1893, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_463 :
    b6tc_00b_odBoxOk 2
      ⟨1893, 1894, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_464 :
    b6tc_00b_odBoxOk 2
      ⟨1894, 1895, 256, 59, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_465 :
    b6tc_00b_odBoxOk 2
      ⟨1895, 1897, 256, 53, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_466 :
    b6tc_00b_odBoxOk 2
      ⟨1897, 1899, 256, 53, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_467 :
    b6tc_00b_odBoxOk 2
      ⟨1899, 1901, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_468 :
    b6tc_00b_odBoxOk 2
      ⟨1901, 1903, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_469 :
    b6tc_00b_odBoxOk 2
      ⟨1903, 1905, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_470 :
    b6tc_00b_odBoxOk 2
      ⟨1905, 1907, 256, 53, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_471 :
    b6tc_00b_odBoxOk 2
      ⟨1907, 1909, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_472 :
    b6tc_00b_odBoxOk 2
      ⟨1909, 1911, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_473 :
    b6tc_00b_odBoxOk 2
      ⟨1911, 1913, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_474 :
    b6tc_00b_odBoxOk 2
      ⟨1913, 1915, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_475 :
    b6tc_00b_odBoxOk 2
      ⟨1915, 1917, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_476 :
    b6tc_00b_odBoxOk 2
      ⟨1917, 1919, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_477 :
    b6tc_00b_odBoxOk 2
      ⟨1919, 1921, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_478 :
    b6tc_00b_odBoxOk 2
      ⟨1921, 1923, 256, 53, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_479 :
    b6tc_00b_odBoxOk 2
      ⟨1923, 1925, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_480 :
    b6tc_00b_odBoxOk 2
      ⟨1925, 1927, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_481 :
    b6tc_00b_odBoxOk 2
      ⟨1927, 1929, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_482 :
    b6tc_00b_odBoxOk 2
      ⟨1929, 1931, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_483 :
    b6tc_00b_odBoxOk 2
      ⟨1931, 1933, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_484 :
    b6tc_00b_odBoxOk 2
      ⟨1933, 1935, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_485 :
    b6tc_00b_odBoxOk 2
      ⟨1935, 1937, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_486 :
    b6tc_00b_odBoxOk 2
      ⟨1937, 1939, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_487 :
    b6tc_00b_odBoxOk 2
      ⟨1939, 1941, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_488 :
    b6tc_00b_odBoxOk 2
      ⟨1941, 1943, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_489 :
    b6tc_00b_odBoxOk 2
      ⟨1943, 1945, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_490 :
    b6tc_00b_odBoxOk 2
      ⟨1945, 1947, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_491 :
    b6tc_00b_odBoxOk 2
      ⟨1947, 1949, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_492 :
    b6tc_00b_odBoxOk 2
      ⟨1949, 1951, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_493 :
    b6tc_00b_odBoxOk 2
      ⟨1951, 1953, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_494 :
    b6tc_00b_odBoxOk 2
      ⟨1953, 1955, 256, 53, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_495 :
    b6tc_00b_odBoxOk 2
      ⟨1955, 1957, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_496 :
    b6tc_00b_odBoxOk 2
      ⟨1957, 1959, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_497 :
    b6tc_00b_odBoxOk 2
      ⟨1959, 1961, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_498 :
    b6tc_00b_odBoxOk 2
      ⟨1961, 1963, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_499 :
    b6tc_00b_odBoxOk 2
      ⟨1963, 1965, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_500 :
    b6tc_00b_odBoxOk 2
      ⟨1965, 1967, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_501 :
    b6tc_00b_odBoxOk 2
      ⟨1967, 1969, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_502 :
    b6tc_00b_odBoxOk 2
      ⟨1969, 1971, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_503 :
    b6tc_00b_odBoxOk 2
      ⟨1971, 1973, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_504 :
    b6tc_00b_odBoxOk 2
      ⟨1973, 1975, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_505 :
    b6tc_00b_odBoxOk 2
      ⟨1975, 1977, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_506 :
    b6tc_00b_odBoxOk 2
      ⟨1977, 1979, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_507 :
    b6tc_00b_odBoxOk 2
      ⟨1979, 1981, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_508 :
    b6tc_00b_odBoxOk 2
      ⟨1981, 1983, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_509 :
    b6tc_00b_odBoxOk 2
      ⟨1983, 1985, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_510 :
    b6tc_00b_odBoxOk 2
      ⟨1985, 1987, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_511 :
    b6tc_00b_odBoxOk 2
      ⟨1987, 1989, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_512 :
    b6tc_00b_odBoxOk 2
      ⟨1989, 1991, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_513 :
    b6tc_00b_odBoxOk 2
      ⟨1991, 1993, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_514 :
    b6tc_00b_odBoxOk 2
      ⟨1993, 1995, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_515 :
    b6tc_00b_odBoxOk 2
      ⟨1995, 1997, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_516 :
    b6tc_00b_odBoxOk 2
      ⟨1997, 1999, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_517 :
    b6tc_00b_odBoxOk 2
      ⟨1999, 2001, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_518 :
    b6tc_00b_odBoxOk 2
      ⟨2001, 2003, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_519 :
    b6tc_00b_odBoxOk 2
      ⟨2003, 2005, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_520 :
    b6tc_00b_odBoxOk 2
      ⟨2005, 2007, 256, 53, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_521 :
    b6tc_00b_odBoxOk 2
      ⟨2007, 2009, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_522 :
    b6tc_00b_odBoxOk 2
      ⟨2009, 2011, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_523 :
    b6tc_00b_odBoxOk 2
      ⟨2011, 2013, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_524 :
    b6tc_00b_odBoxOk 2
      ⟨2013, 2015, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_525 :
    b6tc_00b_odBoxOk 2
      ⟨2015, 2017, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_526 :
    b6tc_00b_odBoxOk 2
      ⟨2017, 2019, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_527 :
    b6tc_00b_odBoxOk 2
      ⟨2019, 2021, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_528 :
    b6tc_00b_odBoxOk 2
      ⟨2021, 2023, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_529 :
    b6tc_00b_odBoxOk 2
      ⟨2023, 2025, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_530 :
    b6tc_00b_odBoxOk 2
      ⟨2025, 2027, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_531 :
    b6tc_00b_odBoxOk 2
      ⟨2027, 2029, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_532 :
    b6tc_00b_odBoxOk 2
      ⟨2029, 2031, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_533 :
    b6tc_00b_odBoxOk 2
      ⟨2031, 2033, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_534 :
    b6tc_00b_odBoxOk 2
      ⟨2033, 2035, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_535 :
    b6tc_00b_odBoxOk 2
      ⟨2035, 2037, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_536 :
    b6tc_00b_odBoxOk 2
      ⟨2037, 2039, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_537 :
    b6tc_00b_odBoxOk 2
      ⟨2039, 2041, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_538 :
    b6tc_00b_odBoxOk 2
      ⟨2041, 2043, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_539 :
    b6tc_00b_odBoxOk 2
      ⟨2043, 2045, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_540 :
    b6tc_00b_odBoxOk 2
      ⟨2045, 2047, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_541 :
    b6tc_00b_odBoxOk 2
      ⟨2047, 2049, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_542 :
    b6tc_00b_odBoxOk 2
      ⟨2049, 2051, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_543 :
    b6tc_00b_odBoxOk 2
      ⟨2051, 2053, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_544 :
    b6tc_00b_odBoxOk 2
      ⟨2053, 2055, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_545 :
    b6tc_00b_odBoxOk 2
      ⟨2055, 2059, 256, 52, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_546 :
    b6tc_00b_odBoxOk 2
      ⟨2059, 2063, 256, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_547 :
    b6tc_00b_odBoxOk 2
      ⟨2063, 2067, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_548 :
    b6tc_00b_odBoxOk 2
      ⟨2067, 2071, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_549 :
    b6tc_00b_odBoxOk 2
      ⟨2071, 2075, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_550 :
    b6tc_00b_odBoxOk 2
      ⟨2075, 2079, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_551 :
    b6tc_00b_odBoxOk 2
      ⟨2079, 2083, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_552 :
    b6tc_00b_odBoxOk 2
      ⟨2083, 2087, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_553 :
    b6tc_00b_odBoxOk 2
      ⟨2087, 2091, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_554 :
    b6tc_00b_odBoxOk 2
      ⟨2091, 2095, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_555 :
    b6tc_00b_odBoxOk 2
      ⟨2095, 2099, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_556 :
    b6tc_00b_odBoxOk 2
      ⟨2099, 2103, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_557 :
    b6tc_00b_odBoxOk 2
      ⟨2103, 2107, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_558 :
    b6tc_00b_odBoxOk 2
      ⟨2107, 2111, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_559 :
    b6tc_00b_odBoxOk 2
      ⟨2111, 2115, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_560 :
    b6tc_00b_odBoxOk 2
      ⟨2115, 2119, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_561 :
    b6tc_00b_odBoxOk 2
      ⟨2119, 2123, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_562 :
    b6tc_00b_odBoxOk 2
      ⟨2123, 2127, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_563 :
    b6tc_00b_odBoxOk 2
      ⟨2127, 2131, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_564 :
    b6tc_00b_odBoxOk 2
      ⟨2131, 2135, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_565 :
    b6tc_00b_odBoxOk 2
      ⟨2135, 2139, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_566 :
    b6tc_00b_odBoxOk 2
      ⟨2139, 2143, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_567 :
    b6tc_00b_odBoxOk 2
      ⟨2143, 2147, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_568 :
    b6tc_00b_odBoxOk 2
      ⟨2147, 2151, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_569 :
    b6tc_00b_odBoxOk 2
      ⟨2151, 2155, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_570 :
    b6tc_00b_odBoxOk 2
      ⟨2155, 2159, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_571 :
    b6tc_00b_odBoxOk 2
      ⟨2159, 2163, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_572 :
    b6tc_00b_odBoxOk 2
      ⟨2163, 2167, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_573 :
    b6tc_00b_odBoxOk 2
      ⟨2167, 2171, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_574 :
    b6tc_00b_odBoxOk 2
      ⟨2171, 2175, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_575 :
    b6tc_00b_odBoxOk 2
      ⟨2175, 2179, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_576 :
    b6tc_00b_odBoxOk 2
      ⟨2179, 2183, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_577 :
    b6tc_00b_odBoxOk 2
      ⟨2183, 2187, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_578 :
    b6tc_00b_odBoxOk 2
      ⟨2187, 2191, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_579 :
    b6tc_00b_odBoxOk 2
      ⟨2191, 2195, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_580 :
    b6tc_00b_odBoxOk 2
      ⟨2195, 2199, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_581 :
    b6tc_00b_odBoxOk 2
      ⟨2199, 2203, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_582 :
    b6tc_00b_odBoxOk 2
      ⟨2203, 2207, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_583 :
    b6tc_00b_odBoxOk 2
      ⟨2207, 2211, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_584 :
    b6tc_00b_odBoxOk 2
      ⟨2211, 2215, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_585 :
    b6tc_00b_odBoxOk 2
      ⟨2215, 2219, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_586 :
    b6tc_00b_odBoxOk 2
      ⟨2219, 2223, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_587 :
    b6tc_00b_odBoxOk 2
      ⟨2223, 2227, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_588 :
    b6tc_00b_odBoxOk 2
      ⟨2227, 2231, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_589 :
    b6tc_00b_odBoxOk 2
      ⟨2231, 2235, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_590 :
    b6tc_00b_odBoxOk 2
      ⟨2235, 2239, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_591 :
    b6tc_00b_odBoxOk 2
      ⟨2239, 2243, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_592 :
    b6tc_00b_odBoxOk 2
      ⟨2243, 2247, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_593 :
    b6tc_00b_odBoxOk 2
      ⟨2247, 2251, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_594 :
    b6tc_00b_odBoxOk 2
      ⟨2251, 2255, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_595 :
    b6tc_00b_odBoxOk 2
      ⟨2255, 2259, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_596 :
    b6tc_00b_odBoxOk 2
      ⟨2259, 2263, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_597 :
    b6tc_00b_odBoxOk 2
      ⟨2263, 2267, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_598 :
    b6tc_00b_odBoxOk 2
      ⟨2267, 2271, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_599 :
    b6tc_00b_odBoxOk 2
      ⟨2271, 2275, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_600 :
    b6tc_00b_odBoxOk 2
      ⟨2275, 2279, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_601 :
    b6tc_00b_odBoxOk 2
      ⟨2279, 2283, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_602 :
    b6tc_00b_odBoxOk 2
      ⟨2283, 2287, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_603 :
    b6tc_00b_odBoxOk 2
      ⟨2287, 2291, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_604 :
    b6tc_00b_odBoxOk 2
      ⟨2291, 2295, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_605 :
    b6tc_00b_odBoxOk 2
      ⟨2295, 2299, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_606 :
    b6tc_00b_odBoxOk 2
      ⟨2299, 2303, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_607 :
    b6tc_00b_odBoxOk 2
      ⟨2303, 2307, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_608 :
    b6tc_00b_odBoxOk 2
      ⟨2307, 2311, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_609 :
    b6tc_00b_odBoxOk 2
      ⟨2311, 2315, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_610 :
    b6tc_00b_odBoxOk 2
      ⟨2315, 2319, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_611 :
    b6tc_00b_odBoxOk 2
      ⟨2319, 2323, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_612 :
    b6tc_00b_odBoxOk 2
      ⟨2323, 2327, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_613 :
    b6tc_00b_odBoxOk 2
      ⟨2327, 2331, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_614 :
    b6tc_00b_odBoxOk 2
      ⟨2331, 2335, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_615 :
    b6tc_00b_odBoxOk 2
      ⟨2335, 2339, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_616 :
    b6tc_00b_odBoxOk 2
      ⟨2339, 2343, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_617 :
    b6tc_00b_odBoxOk 2
      ⟨2343, 2347, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_618 :
    b6tc_00b_odBoxOk 2
      ⟨2347, 2351, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_619 :
    b6tc_00b_odBoxOk 2
      ⟨2351, 2355, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_620 :
    b6tc_00b_odBoxOk 2
      ⟨2355, 2359, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_621 :
    b6tc_00b_odBoxOk 2
      ⟨2359, 2363, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_622 :
    b6tc_00b_odBoxOk 2
      ⟨2363, 2367, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_623 :
    b6tc_00b_odBoxOk 2
      ⟨2367, 2371, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_624 :
    b6tc_00b_odBoxOk 2
      ⟨2371, 2375, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_625 :
    b6tc_00b_odBoxOk 2
      ⟨2375, 2379, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_626 :
    b6tc_00b_odBoxOk 2
      ⟨2379, 2383, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_627 :
    b6tc_00b_odBoxOk 2
      ⟨2383, 2387, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_628 :
    b6tc_00b_odBoxOk 2
      ⟨2387, 2391, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_629 :
    b6tc_00b_odBoxOk 2
      ⟨2391, 2395, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_630 :
    b6tc_00b_odBoxOk 2
      ⟨2395, 2399, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_631 :
    b6tc_00b_odBoxOk 2
      ⟨2399, 2403, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_632 :
    b6tc_00b_odBoxOk 2
      ⟨2403, 2407, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_633 :
    b6tc_00b_odBoxOk 2
      ⟨2407, 2411, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_634 :
    b6tc_00b_odBoxOk 2
      ⟨2411, 2415, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_635 :
    b6tc_00b_odBoxOk 2
      ⟨2415, 2419, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_636 :
    b6tc_00b_odBoxOk 2
      ⟨2419, 2423, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_637 :
    b6tc_00b_odBoxOk 2
      ⟨2423, 2427, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_638 :
    b6tc_00b_odBoxOk 2
      ⟨2427, 2431, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_639 :
    b6tc_00b_odBoxOk 2
      ⟨2431, 2435, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_640 :
    b6tc_00b_odBoxOk 2
      ⟨2435, 2439, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_641 :
    b6tc_00b_odBoxOk 2
      ⟨2439, 2443, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_642 :
    b6tc_00b_odBoxOk 2
      ⟨2443, 2447, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_643 :
    b6tc_00b_odBoxOk 2
      ⟨2447, 2451, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_644 :
    b6tc_00b_odBoxOk 2
      ⟨2451, 2455, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_645 :
    b6tc_00b_odBoxOk 2
      ⟨2455, 2459, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_646 :
    b6tc_00b_odBoxOk 2
      ⟨2459, 2463, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_647 :
    b6tc_00b_odBoxOk 2
      ⟨2463, 2467, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_648 :
    b6tc_00b_odBoxOk 2
      ⟨2467, 2471, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_649 :
    b6tc_00b_odBoxOk 2
      ⟨2471, 2475, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_650 :
    b6tc_00b_odBoxOk 2
      ⟨2475, 2479, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_651 :
    b6tc_00b_odBoxOk 2
      ⟨2479, 2483, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_652 :
    b6tc_00b_odBoxOk 2
      ⟨2483, 2487, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_653 :
    b6tc_00b_odBoxOk 2
      ⟨2487, 2491, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_654 :
    b6tc_00b_odBoxOk 2
      ⟨2491, 2495, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_655 :
    b6tc_00b_odBoxOk 2
      ⟨2495, 2499, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_656 :
    b6tc_00b_odBoxOk 2
      ⟨2499, 2503, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_657 :
    b6tc_00b_odBoxOk 2
      ⟨2503, 2507, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_658 :
    b6tc_00b_odBoxOk 2
      ⟨2507, 2511, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_659 :
    b6tc_00b_odBoxOk 2
      ⟨2511, 2515, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_660 :
    b6tc_00b_odBoxOk 2
      ⟨2515, 2519, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_661 :
    b6tc_00b_odBoxOk 2
      ⟨2519, 2523, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_662 :
    b6tc_00b_odBoxOk 2
      ⟨2523, 2527, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_663 :
    b6tc_00b_odBoxOk 2
      ⟨2527, 2531, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_664 :
    b6tc_00b_odBoxOk 2
      ⟨2531, 2535, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_665 :
    b6tc_00b_odBoxOk 2
      ⟨2535, 2539, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_666 :
    b6tc_00b_odBoxOk 2
      ⟨2539, 2543, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_667 :
    b6tc_00b_odBoxOk 2
      ⟨2543, 2547, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_668 :
    b6tc_00b_odBoxOk 2
      ⟨2547, 2551, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_669 :
    b6tc_00b_odBoxOk 2
      ⟨2551, 2555, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_670 :
    b6tc_00b_odBoxOk 2
      ⟨2555, 2559, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_671 :
    b6tc_00b_odBoxOk 2
      ⟨2559, 2563, 256, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_672 :
    b6tc_00b_odBoxOk 2
      ⟨2563, 2567, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_673 :
    b6tc_00b_odBoxOk 2
      ⟨2567, 2571, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_674 :
    b6tc_00b_odBoxOk 2
      ⟨2571, 2575, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_675 :
    b6tc_00b_odBoxOk 2
      ⟨2575, 2579, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_676 :
    b6tc_00b_odBoxOk 2
      ⟨2579, 2583, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_677 :
    b6tc_00b_odBoxOk 2
      ⟨2583, 2587, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_678 :
    b6tc_00b_odBoxOk 2
      ⟨2587, 2591, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_679 :
    b6tc_00b_odBoxOk 2
      ⟨2591, 2595, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_680 :
    b6tc_00b_odBoxOk 2
      ⟨2595, 2599, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_681 :
    b6tc_00b_odBoxOk 2
      ⟨2599, 2603, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_682 :
    b6tc_00b_odBoxOk 2
      ⟨2603, 2607, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_683 :
    b6tc_00b_odBoxOk 2
      ⟨2607, 2611, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_684 :
    b6tc_00b_odBoxOk 2
      ⟨2611, 2615, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_685 :
    b6tc_00b_odBoxOk 2
      ⟨2615, 2619, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_686 :
    b6tc_00b_odBoxOk 2
      ⟨2619, 2623, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_687 :
    b6tc_00b_odBoxOk 2
      ⟨2623, 2627, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_688 :
    b6tc_00b_odBoxOk 2
      ⟨2627, 2631, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_689 :
    b6tc_00b_odBoxOk 2
      ⟨2631, 2635, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_690 :
    b6tc_00b_odBoxOk 2
      ⟨2635, 2639, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_691 :
    b6tc_00b_odBoxOk 2
      ⟨2639, 2643, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_692 :
    b6tc_00b_odBoxOk 2
      ⟨2643, 2647, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_693 :
    b6tc_00b_odBoxOk 2
      ⟨2647, 2651, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_694 :
    b6tc_00b_odBoxOk 2
      ⟨2651, 2655, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_695 :
    b6tc_00b_odBoxOk 2
      ⟨2655, 2659, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_696 :
    b6tc_00b_odBoxOk 2
      ⟨2659, 2663, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_697 :
    b6tc_00b_odBoxOk 2
      ⟨2663, 2667, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_698 :
    b6tc_00b_odBoxOk 2
      ⟨2667, 2671, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_699 :
    b6tc_00b_odBoxOk 2
      ⟨2671, 2675, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_700 :
    b6tc_00b_odBoxOk 2
      ⟨2675, 2679, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_701 :
    b6tc_00b_odBoxOk 2
      ⟨2679, 2683, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_702 :
    b6tc_00b_odBoxOk 2
      ⟨2683, 2687, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_703 :
    b6tc_00b_odBoxOk 2
      ⟨2687, 2691, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_704 :
    b6tc_00b_odBoxOk 2
      ⟨2691, 2695, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_705 :
    b6tc_00b_odBoxOk 2
      ⟨2695, 2699, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_706 :
    b6tc_00b_odBoxOk 2
      ⟨2699, 2703, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_707 :
    b6tc_00b_odBoxOk 2
      ⟨2703, 2707, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_708 :
    b6tc_00b_odBoxOk 2
      ⟨2707, 2711, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_709 :
    b6tc_00b_odBoxOk 2
      ⟨2711, 2715, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_710 :
    b6tc_00b_odBoxOk 2
      ⟨2715, 2719, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_711 :
    b6tc_00b_odBoxOk 2
      ⟨2719, 2723, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_712 :
    b6tc_00b_odBoxOk 2
      ⟨2723, 2727, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_713 :
    b6tc_00b_odBoxOk 2
      ⟨2727, 2731, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_714 :
    b6tc_00b_odBoxOk 2
      ⟨2731, 2735, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_715 :
    b6tc_00b_odBoxOk 2
      ⟨2735, 2739, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_716 :
    b6tc_00b_odBoxOk 2
      ⟨2739, 2743, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_717 :
    b6tc_00b_odBoxOk 2
      ⟨2743, 2747, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_718 :
    b6tc_00b_odBoxOk 2
      ⟨2747, 2751, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_719 :
    b6tc_00b_odBoxOk 2
      ⟨2751, 2755, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_720 :
    b6tc_00b_odBoxOk 2
      ⟨2755, 2759, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_721 :
    b6tc_00b_odBoxOk 2
      ⟨2759, 2763, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_722 :
    b6tc_00b_odBoxOk 2
      ⟨2763, 2767, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_723 :
    b6tc_00b_odBoxOk 2
      ⟨2767, 2771, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_724 :
    b6tc_00b_odBoxOk 2
      ⟨2771, 2775, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_725 :
    b6tc_00b_odBoxOk 2
      ⟨2775, 2779, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_726 :
    b6tc_00b_odBoxOk 2
      ⟨2779, 2783, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_727 :
    b6tc_00b_odBoxOk 2
      ⟨2783, 2787, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_728 :
    b6tc_00b_odBoxOk 2
      ⟨2787, 2791, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_729 :
    b6tc_00b_odBoxOk 2
      ⟨2791, 2795, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_730 :
    b6tc_00b_odBoxOk 2
      ⟨2795, 2799, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_731 :
    b6tc_00b_odBoxOk 2
      ⟨2799, 2803, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_732 :
    b6tc_00b_odBoxOk 2
      ⟨2803, 2807, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_733 :
    b6tc_00b_odBoxOk 2
      ⟨2807, 2811, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_734 :
    b6tc_00b_odBoxOk 2
      ⟨2811, 2815, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_735 :
    b6tc_00b_odBoxOk 2
      ⟨2815, 2819, 256, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_736 :
    b6tc_00b_odBoxOk 2
      ⟨2819, 2823, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_737 :
    b6tc_00b_odBoxOk 2
      ⟨2823, 2827, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_738 :
    b6tc_00b_odBoxOk 2
      ⟨2827, 2831, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_739 :
    b6tc_00b_odBoxOk 2
      ⟨2831, 2835, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_740 :
    b6tc_00b_odBoxOk 2
      ⟨2835, 2839, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_741 :
    b6tc_00b_odBoxOk 2
      ⟨2839, 2843, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_742 :
    b6tc_00b_odBoxOk 2
      ⟨2843, 2847, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_743 :
    b6tc_00b_odBoxOk 2
      ⟨2847, 2851, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_744 :
    b6tc_00b_odBoxOk 2
      ⟨2851, 2855, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_745 :
    b6tc_00b_odBoxOk 2
      ⟨2855, 2859, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_746 :
    b6tc_00b_odBoxOk 2
      ⟨2859, 2863, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_747 :
    b6tc_00b_odBoxOk 2
      ⟨2863, 2867, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_748 :
    b6tc_00b_odBoxOk 2
      ⟨2867, 2871, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_749 :
    b6tc_00b_odBoxOk 2
      ⟨2871, 2875, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_750 :
    b6tc_00b_odBoxOk 2
      ⟨2875, 2879, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_751 :
    b6tc_00b_odBoxOk 2
      ⟨2879, 2883, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_752 :
    b6tc_00b_odBoxOk 2
      ⟨2883, 2887, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_753 :
    b6tc_00b_odBoxOk 2
      ⟨2887, 2891, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_754 :
    b6tc_00b_odBoxOk 2
      ⟨2891, 2895, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_755 :
    b6tc_00b_odBoxOk 2
      ⟨2895, 2899, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_756 :
    b6tc_00b_odBoxOk 2
      ⟨2899, 2903, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_757 :
    b6tc_00b_odBoxOk 2
      ⟨2903, 2907, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_758 :
    b6tc_00b_odBoxOk 2
      ⟨2907, 2911, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_759 :
    b6tc_00b_odBoxOk 2
      ⟨2911, 2915, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_760 :
    b6tc_00b_odBoxOk 2
      ⟨2915, 2919, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_761 :
    b6tc_00b_odBoxOk 2
      ⟨2919, 2923, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_762 :
    b6tc_00b_odBoxOk 2
      ⟨2923, 2927, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_763 :
    b6tc_00b_odBoxOk 2
      ⟨2927, 2931, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_764 :
    b6tc_00b_odBoxOk 2
      ⟨2931, 2935, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_765 :
    b6tc_00b_odBoxOk 2
      ⟨2935, 2939, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_766 :
    b6tc_00b_odBoxOk 2
      ⟨2939, 2943, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_767 :
    b6tc_00b_odBoxOk 2
      ⟨2943, 2947, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_768 :
    b6tc_00b_odBoxOk 2
      ⟨2947, 2951, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_769 :
    b6tc_00b_odBoxOk 2
      ⟨2951, 2955, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_770 :
    b6tc_00b_odBoxOk 2
      ⟨2955, 2959, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_771 :
    b6tc_00b_odBoxOk 2
      ⟨2959, 2963, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_772 :
    b6tc_00b_odBoxOk 2
      ⟨2963, 2967, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_773 :
    b6tc_00b_odBoxOk 2
      ⟨2967, 2971, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_774 :
    b6tc_00b_odBoxOk 2
      ⟨2971, 2975, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_775 :
    b6tc_00b_odBoxOk 2
      ⟨2975, 2979, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_776 :
    b6tc_00b_odBoxOk 2
      ⟨2979, 2983, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_777 :
    b6tc_00b_odBoxOk 2
      ⟨2983, 2987, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_778 :
    b6tc_00b_odBoxOk 2
      ⟨2987, 2991, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_779 :
    b6tc_00b_odBoxOk 2
      ⟨2991, 2995, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_780 :
    b6tc_00b_odBoxOk 2
      ⟨2995, 2999, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_781 :
    b6tc_00b_odBoxOk 2
      ⟨2999, 3003, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_782 :
    b6tc_00b_odBoxOk 2
      ⟨3003, 3007, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_783 :
    b6tc_00b_odBoxOk 2
      ⟨3007, 3011, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_784 :
    b6tc_00b_odBoxOk 2
      ⟨3011, 3015, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_785 :
    b6tc_00b_odBoxOk 2
      ⟨3015, 3019, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_786 :
    b6tc_00b_odBoxOk 2
      ⟨3019, 3023, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_787 :
    b6tc_00b_odBoxOk 2
      ⟨3023, 3027, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_788 :
    b6tc_00b_odBoxOk 2
      ⟨3027, 3031, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_789 :
    b6tc_00b_odBoxOk 2
      ⟨3031, 3035, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_790 :
    b6tc_00b_odBoxOk 2
      ⟨3035, 3039, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_791 :
    b6tc_00b_odBoxOk 2
      ⟨3039, 3043, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_792 :
    b6tc_00b_odBoxOk 2
      ⟨3043, 3047, 256, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_793 :
    b6tc_00b_odBoxOk 2
      ⟨3047, 3051, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_794 :
    b6tc_00b_odBoxOk 2
      ⟨3051, 3055, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_795 :
    b6tc_00b_odBoxOk 2
      ⟨3055, 3059, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_796 :
    b6tc_00b_odBoxOk 2
      ⟨3059, 3063, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_797 :
    b6tc_00b_odBoxOk 2
      ⟨3063, 3067, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_798 :
    b6tc_00b_odBoxOk 2
      ⟨3067, 3071, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_799 :
    b6tc_00b_odBoxOk 2
      ⟨3071, 3075, 256, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_800 :
    b6tc_00b_odBoxOk 2
      ⟨3075, 3079, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_801 :
    b6tc_00b_odBoxOk 2
      ⟨3079, 3083, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_802 :
    b6tc_00b_odBoxOk 2
      ⟨3083, 3087, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_803 :
    b6tc_00b_odBoxOk 2
      ⟨3087, 3091, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_804 :
    b6tc_00b_odBoxOk 2
      ⟨3091, 3095, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_805 :
    b6tc_00b_odBoxOk 2
      ⟨3095, 3099, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_806 :
    b6tc_00b_odBoxOk 2
      ⟨3099, 3103, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_807 :
    b6tc_00b_odBoxOk 2
      ⟨3103, 3107, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_808 :
    b6tc_00b_odBoxOk 2
      ⟨3107, 3111, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_809 :
    b6tc_00b_odBoxOk 2
      ⟨3111, 3115, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_810 :
    b6tc_00b_odBoxOk 2
      ⟨3115, 3119, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_811 :
    b6tc_00b_odBoxOk 2
      ⟨3119, 3123, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_812 :
    b6tc_00b_odBoxOk 2
      ⟨3123, 3127, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_813 :
    b6tc_00b_odBoxOk 2
      ⟨3127, 3131, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_814 :
    b6tc_00b_odBoxOk 2
      ⟨3131, 3135, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_815 :
    b6tc_00b_odBoxOk 2
      ⟨3135, 3139, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_816 :
    b6tc_00b_odBoxOk 2
      ⟨3139, 3143, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_817 :
    b6tc_00b_odBoxOk 2
      ⟨3143, 3147, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_818 :
    b6tc_00b_odBoxOk 2
      ⟨3147, 3151, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_819 :
    b6tc_00b_odBoxOk 2
      ⟨3151, 3155, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_820 :
    b6tc_00b_odBoxOk 2
      ⟨3155, 3159, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_821 :
    b6tc_00b_odBoxOk 2
      ⟨3159, 3163, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_822 :
    b6tc_00b_odBoxOk 2
      ⟨3163, 3167, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_823 :
    b6tc_00b_odBoxOk 2
      ⟨3167, 3171, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_824 :
    b6tc_00b_odBoxOk 2
      ⟨3171, 3175, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_825 :
    b6tc_00b_odBoxOk 2
      ⟨3175, 3179, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_826 :
    b6tc_00b_odBoxOk 2
      ⟨3179, 3183, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_827 :
    b6tc_00b_odBoxOk 2
      ⟨3183, 3187, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_828 :
    b6tc_00b_odBoxOk 2
      ⟨3187, 3191, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_829 :
    b6tc_00b_odBoxOk 2
      ⟨3191, 3195, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_830 :
    b6tc_00b_odBoxOk 2
      ⟨3195, 3199, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_831 :
    b6tc_00b_odBoxOk 2
      ⟨3199, 3203, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_832 :
    b6tc_00b_odBoxOk 2
      ⟨3203, 3207, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_833 :
    b6tc_00b_odBoxOk 2
      ⟨3207, 3211, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_834 :
    b6tc_00b_odBoxOk 2
      ⟨3211, 3215, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_835 :
    b6tc_00b_odBoxOk 2
      ⟨3215, 3219, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_836 :
    b6tc_00b_odBoxOk 2
      ⟨3219, 3223, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_837 :
    b6tc_00b_odBoxOk 2
      ⟨3223, 3227, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_838 :
    b6tc_00b_odBoxOk 2
      ⟨3227, 3231, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_839 :
    b6tc_00b_odBoxOk 2
      ⟨3231, 3235, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_840 :
    b6tc_00b_odBoxOk 2
      ⟨3235, 3239, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_841 :
    b6tc_00b_odBoxOk 2
      ⟨3239, 3243, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_842 :
    b6tc_00b_odBoxOk 2
      ⟨3243, 3247, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_843 :
    b6tc_00b_odBoxOk 2
      ⟨3247, 3251, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_844 :
    b6tc_00b_odBoxOk 2
      ⟨3251, 3255, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_845 :
    b6tc_00b_odBoxOk 2
      ⟨3255, 3259, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_846 :
    b6tc_00b_odBoxOk 2
      ⟨3259, 3263, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_847 :
    b6tc_00b_odBoxOk 2
      ⟨3263, 3267, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_848 :
    b6tc_00b_odBoxOk 2
      ⟨3267, 3271, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_849 :
    b6tc_00b_odBoxOk 2
      ⟨3271, 3275, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_850 :
    b6tc_00b_odBoxOk 2
      ⟨3275, 3279, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_851 :
    b6tc_00b_odBoxOk 2
      ⟨3279, 3283, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_852 :
    b6tc_00b_odBoxOk 2
      ⟨3283, 3287, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_853 :
    b6tc_00b_odBoxOk 2
      ⟨3287, 3291, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_854 :
    b6tc_00b_odBoxOk 2
      ⟨3291, 3295, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_855 :
    b6tc_00b_odBoxOk 2
      ⟨3295, 3299, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_856 :
    b6tc_00b_odBoxOk 2
      ⟨3299, 3303, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_857 :
    b6tc_00b_odBoxOk 2
      ⟨3303, 3307, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_858 :
    b6tc_00b_odBoxOk 2
      ⟨3307, 3311, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_859 :
    b6tc_00b_odBoxOk 2
      ⟨3311, 3315, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_860 :
    b6tc_00b_odBoxOk 2
      ⟨3315, 3319, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_861 :
    b6tc_00b_odBoxOk 2
      ⟨3319, 3323, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_862 :
    b6tc_00b_odBoxOk 2
      ⟨3323, 3327, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_863 :
    b6tc_00b_odBoxOk 2
      ⟨3327, 3331, 256, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_864 :
    b6tc_00b_odBoxOk 2
      ⟨3331, 3335, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_865 :
    b6tc_00b_odBoxOk 2
      ⟨3335, 3339, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_866 :
    b6tc_00b_odBoxOk 2
      ⟨3339, 3343, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_867 :
    b6tc_00b_odBoxOk 2
      ⟨3343, 3347, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_868 :
    b6tc_00b_odBoxOk 2
      ⟨3347, 3351, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_869 :
    b6tc_00b_odBoxOk 2
      ⟨3351, 3355, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_870 :
    b6tc_00b_odBoxOk 2
      ⟨3355, 3359, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_871 :
    b6tc_00b_odBoxOk 2
      ⟨3359, 3363, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_872 :
    b6tc_00b_odBoxOk 2
      ⟨3363, 3367, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_873 :
    b6tc_00b_odBoxOk 2
      ⟨3367, 3371, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_874 :
    b6tc_00b_odBoxOk 2
      ⟨3371, 3375, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_875 :
    b6tc_00b_odBoxOk 2
      ⟨3375, 3379, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_876 :
    b6tc_00b_odBoxOk 2
      ⟨3379, 3383, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_877 :
    b6tc_00b_odBoxOk 2
      ⟨3383, 3387, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_878 :
    b6tc_00b_odBoxOk 2
      ⟨3387, 3391, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_879 :
    b6tc_00b_odBoxOk 2
      ⟨3391, 3395, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_880 :
    b6tc_00b_odBoxOk 2
      ⟨3395, 3399, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_881 :
    b6tc_00b_odBoxOk 2
      ⟨3399, 3403, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_882 :
    b6tc_00b_odBoxOk 2
      ⟨3403, 3407, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_883 :
    b6tc_00b_odBoxOk 2
      ⟨3407, 3411, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_884 :
    b6tc_00b_odBoxOk 2
      ⟨3411, 3415, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_885 :
    b6tc_00b_odBoxOk 2
      ⟨3415, 3419, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_886 :
    b6tc_00b_odBoxOk 2
      ⟨3419, 3423, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_887 :
    b6tc_00b_odBoxOk 2
      ⟨3423, 3427, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_888 :
    b6tc_00b_odBoxOk 2
      ⟨3427, 3431, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_889 :
    b6tc_00b_odBoxOk 2
      ⟨3431, 3435, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_890 :
    b6tc_00b_odBoxOk 2
      ⟨3435, 3439, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_891 :
    b6tc_00b_odBoxOk 2
      ⟨3439, 3443, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_892 :
    b6tc_00b_odBoxOk 2
      ⟨3443, 3447, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_893 :
    b6tc_00b_odBoxOk 2
      ⟨3447, 3451, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_894 :
    b6tc_00b_odBoxOk 2
      ⟨3451, 3455, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_895 :
    b6tc_00b_odBoxOk 2
      ⟨3455, 3459, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_896 :
    b6tc_00b_odBoxOk 2
      ⟨3459, 3463, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_897 :
    b6tc_00b_odBoxOk 2
      ⟨3463, 3467, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_898 :
    b6tc_00b_odBoxOk 2
      ⟨3467, 3475, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_899 :
    b6tc_00b_odBoxOk 2
      ⟨3475, 3483, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_900 :
    b6tc_00b_odBoxOk 2
      ⟨3483, 3491, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_901 :
    b6tc_00b_odBoxOk 2
      ⟨3491, 3499, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_902 :
    b6tc_00b_odBoxOk 2
      ⟨3499, 3507, 256, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_903 :
    b6tc_00b_odBoxOk 2
      ⟨3507, 3515, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_904 :
    b6tc_00b_odBoxOk 2
      ⟨3515, 3523, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_905 :
    b6tc_00b_odBoxOk 2
      ⟨3523, 3531, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_906 :
    b6tc_00b_odBoxOk 2
      ⟨3531, 3539, 256, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_907 :
    b6tc_00b_odBoxOk 2
      ⟨3539, 3547, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_908 :
    b6tc_00b_odBoxOk 2
      ⟨3547, 3555, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_909 :
    b6tc_00b_odBoxOk 2
      ⟨3555, 3563, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_910 :
    b6tc_00b_odBoxOk 2
      ⟨3563, 3571, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_911 :
    b6tc_00b_odBoxOk 2
      ⟨3571, 3579, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_912 :
    b6tc_00b_odBoxOk 2
      ⟨3579, 3587, 256, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_913 :
    b6tc_00b_odBoxOk 2
      ⟨3587, 3595, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_914 :
    b6tc_00b_odBoxOk 2
      ⟨3595, 3603, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_915 :
    b6tc_00b_odBoxOk 2
      ⟨3603, 3611, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_916 :
    b6tc_00b_odBoxOk 2
      ⟨3611, 3619, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_917 :
    b6tc_00b_odBoxOk 2
      ⟨3619, 3627, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_918 :
    b6tc_00b_odBoxOk 2
      ⟨3627, 3635, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_919 :
    b6tc_00b_odBoxOk 2
      ⟨3635, 3643, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_920 :
    b6tc_00b_odBoxOk 2
      ⟨3643, 3651, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_921 :
    b6tc_00b_odBoxOk 2
      ⟨3651, 3659, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_922 :
    b6tc_00b_odBoxOk 2
      ⟨3659, 3667, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_923 :
    b6tc_00b_odBoxOk 2
      ⟨3667, 3675, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_924 :
    b6tc_00b_odBoxOk 2
      ⟨3675, 3683, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_925 :
    b6tc_00b_odBoxOk 2
      ⟨3683, 3691, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_926 :
    b6tc_00b_odBoxOk 2
      ⟨3691, 3699, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_927 :
    b6tc_00b_odBoxOk 2
      ⟨3699, 3707, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_928 :
    b6tc_00b_odBoxOk 2
      ⟨3707, 3715, 256, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_929 :
    b6tc_00b_odBoxOk 2
      ⟨3715, 3723, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_930 :
    b6tc_00b_odBoxOk 2
      ⟨3723, 3731, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_931 :
    b6tc_00b_odBoxOk 2
      ⟨3731, 3739, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_932 :
    b6tc_00b_odBoxOk 2
      ⟨3739, 3747, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_933 :
    b6tc_00b_odBoxOk 2
      ⟨3747, 3755, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_934 :
    b6tc_00b_odBoxOk 2
      ⟨3755, 3763, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_935 :
    b6tc_00b_odBoxOk 2
      ⟨3763, 3771, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_936 :
    b6tc_00b_odBoxOk 2
      ⟨3771, 3779, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_937 :
    b6tc_00b_odBoxOk 2
      ⟨3779, 3787, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_938 :
    b6tc_00b_odBoxOk 2
      ⟨3787, 3795, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_939 :
    b6tc_00b_odBoxOk 2
      ⟨3795, 3803, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_940 :
    b6tc_00b_odBoxOk 2
      ⟨3803, 3811, 256, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_941 :
    b6tc_00b_odBoxOk 2
      ⟨3811, 3819, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_942 :
    b6tc_00b_odBoxOk 2
      ⟨3819, 3827, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_943 :
    b6tc_00b_odBoxOk 2
      ⟨3827, 3835, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_944 :
    b6tc_00b_odBoxOk 2
      ⟨3835, 3843, 256, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_945 :
    b6tc_00b_odBoxOk 2
      ⟨3843, 3851, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_946 :
    b6tc_00b_odBoxOk 2
      ⟨3851, 3859, 256, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_947 :
    b6tc_00b_odBoxOk 2
      ⟨3859, 3875, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_948 :
    b6tc_00b_odBoxOk 2
      ⟨3875, 3891, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_949 :
    b6tc_00b_odBoxOk 2
      ⟨3891, 3907, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_950 :
    b6tc_00b_odBoxOk 2
      ⟨3907, 3923, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_951 :
    b6tc_00b_odBoxOk 2
      ⟨3923, 3939, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_952 :
    b6tc_00b_odBoxOk 2
      ⟨3939, 3955, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_953 :
    b6tc_00b_odBoxOk 2
      ⟨3955, 3971, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_954 :
    b6tc_00b_odBoxOk 2
      ⟨3971, 3987, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_955 :
    b6tc_00b_odBoxOk 2
      ⟨3987, 4003, 256, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_956 :
    b6tc_00b_odBoxOk 2
      ⟨4003, 4019, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_957 :
    b6tc_00b_odBoxOk 2
      ⟨4019, 4035, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_958 :
    b6tc_00b_odBoxOk 2
      ⟨4035, 4051, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_959 :
    b6tc_00b_odBoxOk 2
      ⟨4051, 4067, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_960 :
    b6tc_00b_odBoxOk 2
      ⟨4067, 4083, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_961 :
    b6tc_00b_odBoxOk 2
      ⟨4083, 4099, 256, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_962 :
    b6tc_00b_odBoxOk 2
      ⟨4099, 4115, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_963 :
    b6tc_00b_odBoxOk 2
      ⟨4115, 4131, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_964 :
    b6tc_00b_odBoxOk 2
      ⟨4131, 4147, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_965 :
    b6tc_00b_odBoxOk 2
      ⟨4147, 4163, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_966 :
    b6tc_00b_odBoxOk 2
      ⟨4163, 4179, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_967 :
    b6tc_00b_odBoxOk 2
      ⟨4179, 4195, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_968 :
    b6tc_00b_odBoxOk 2
      ⟨4195, 4211, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_969 :
    b6tc_00b_odBoxOk 2
      ⟨4211, 4227, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_970 :
    b6tc_00b_odBoxOk 2
      ⟨4227, 4243, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_971 :
    b6tc_00b_odBoxOk 2
      ⟨4243, 4259, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_972 :
    b6tc_00b_odBoxOk 2
      ⟨4259, 4275, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_973 :
    b6tc_00b_odBoxOk 2
      ⟨4275, 4291, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_974 :
    b6tc_00b_odBoxOk 2
      ⟨4291, 4307, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_975 :
    b6tc_00b_odBoxOk 2
      ⟨4307, 4323, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_976 :
    b6tc_00b_odBoxOk 2
      ⟨4323, 4339, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_977 :
    b6tc_00b_odBoxOk 2
      ⟨4339, 4355, 256, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_978 :
    b6tc_00b_odBoxOk 2
      ⟨4355, 4371, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_979 :
    b6tc_00b_odBoxOk 2
      ⟨4371, 4387, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_980 :
    b6tc_00b_odBoxOk 2
      ⟨4387, 4403, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_981 :
    b6tc_00b_odBoxOk 2
      ⟨4403, 4419, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_982 :
    b6tc_00b_odBoxOk 2
      ⟨4419, 4435, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_983 :
    b6tc_00b_odBoxOk 2
      ⟨4435, 4451, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_984 :
    b6tc_00b_odBoxOk 2
      ⟨4451, 4467, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_985 :
    b6tc_00b_odBoxOk 2
      ⟨4467, 4483, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_986 :
    b6tc_00b_odBoxOk 2
      ⟨4483, 4499, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_987 :
    b6tc_00b_odBoxOk 2
      ⟨4499, 4515, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_988 :
    b6tc_00b_odBoxOk 2
      ⟨4515, 4531, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_989 :
    b6tc_00b_odBoxOk 2
      ⟨4531, 4547, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_990 :
    b6tc_00b_odBoxOk 2
      ⟨4547, 4563, 256, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_991 :
    b6tc_00b_odBoxOk 2
      ⟨4563, 4595, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_992 :
    b6tc_00b_odBoxOk 2
      ⟨4595, 4627, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_993 :
    b6tc_00b_odBoxOk 2
      ⟨4627, 4659, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_994 :
    b6tc_00b_odBoxOk 2
      ⟨4659, 4691, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_995 :
    b6tc_00b_odBoxOk 2
      ⟨4691, 4723, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_996 :
    b6tc_00b_odBoxOk 2
      ⟨4723, 4755, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_997 :
    b6tc_00b_odBoxOk 2
      ⟨4755, 4787, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_998 :
    b6tc_00b_odBoxOk 2
      ⟨4787, 4819, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_999 :
    b6tc_00b_odBoxOk 2
      ⟨4819, 4851, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1000 :
    b6tc_00b_odBoxOk 2
      ⟨4851, 4883, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1001 :
    b6tc_00b_odBoxOk 2
      ⟨4883, 4915, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1002 :
    b6tc_00b_odBoxOk 2
      ⟨4915, 4947, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1003 :
    b6tc_00b_odBoxOk 2
      ⟨4947, 4979, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1004 :
    b6tc_00b_odBoxOk 2
      ⟨4979, 5011, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1005 :
    b6tc_00b_odBoxOk 2
      ⟨5011, 5043, 256, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1006 :
    b6tc_00b_odBoxOk 2
      ⟨5043, 5075, 256, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1007 :
    b6tc_00b_odBoxOk 2
      ⟨5075, 5107, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1008 :
    b6tc_00b_odBoxOk 2
      ⟨5107, 5139, 256, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1009 :
    b6tc_00b_odBoxOk 2
      ⟨5139, 5171, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1010 :
    b6tc_00b_odBoxOk 2
      ⟨5171, 5203, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1011 :
    b6tc_00b_odBoxOk 2
      ⟨5203, 5235, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1012 :
    b6tc_00b_odBoxOk 2
      ⟨5235, 5267, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1013 :
    b6tc_00b_odBoxOk 2
      ⟨5267, 5299, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1014 :
    b6tc_00b_odBoxOk 2
      ⟨5299, 5331, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1015 :
    b6tc_00b_odBoxOk 2
      ⟨5331, 5363, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1016 :
    b6tc_00b_odBoxOk 2
      ⟨5363, 5395, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1017 :
    b6tc_00b_odBoxOk 2
      ⟨5395, 5427, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1018 :
    b6tc_00b_odBoxOk 2
      ⟨5427, 5459, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1019 :
    b6tc_00b_odBoxOk 2
      ⟨5459, 5491, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1020 :
    b6tc_00b_odBoxOk 2
      ⟨5491, 5523, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1021 :
    b6tc_00b_odBoxOk 2
      ⟨5523, 5555, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1022 :
    b6tc_00b_odBoxOk 2
      ⟨5555, 5587, 256, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1023 :
    b6tc_00b_odBoxOk 2
      ⟨5587, 5619, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1024 :
    b6tc_00b_odBoxOk 2
      ⟨5619, 5651, 256, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1025 :
    b6tc_00b_odBoxOk 2
      ⟨5651, 5683, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1026 :
    b6tc_00b_odBoxOk 2
      ⟨5683, 5715, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1027 :
    b6tc_00b_odBoxOk 2
      ⟨5715, 5747, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1028 :
    b6tc_00b_odBoxOk 2
      ⟨5747, 5779, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1029 :
    b6tc_00b_odBoxOk 2
      ⟨5779, 5811, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1030 :
    b6tc_00b_odBoxOk 2
      ⟨5811, 5843, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1031 :
    b6tc_00b_odBoxOk 2
      ⟨5843, 5875, 256, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1032 :
    b6tc_00b_odBoxOk 2
      ⟨5875, 5939, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1033 :
    b6tc_00b_odBoxOk 2
      ⟨5939, 6003, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1034 :
    b6tc_00b_odBoxOk 2
      ⟨6003, 6067, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1035 :
    b6tc_00b_odBoxOk 2
      ⟨6067, 6131, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1036 :
    b6tc_00b_odBoxOk 2
      ⟨6131, 6195, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1037 :
    b6tc_00b_odBoxOk 2
      ⟨6195, 6259, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1038 :
    b6tc_00b_odBoxOk 2
      ⟨6259, 6323, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1039 :
    b6tc_00b_odBoxOk 2
      ⟨6323, 6387, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1040 :
    b6tc_00b_odBoxOk 2
      ⟨6387, 6451, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1041 :
    b6tc_00b_odBoxOk 2
      ⟨6451, 6515, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1042 :
    b6tc_00b_odBoxOk 2
      ⟨6515, 6579, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1043 :
    b6tc_00b_odBoxOk 2
      ⟨6579, 6643, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1044 :
    b6tc_00b_odBoxOk 2
      ⟨6643, 6707, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1045 :
    b6tc_00b_odBoxOk 2
      ⟨6707, 6771, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1046 :
    b6tc_00b_odBoxOk 2
      ⟨6771, 6835, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1047 :
    b6tc_00b_odBoxOk 2
      ⟨6835, 6899, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1048 :
    b6tc_00b_odBoxOk 2
      ⟨6899, 6963, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1049 :
    b6tc_00b_odBoxOk 2
      ⟨6963, 7027, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1050 :
    b6tc_00b_odBoxOk 2
      ⟨7027, 7091, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1051 :
    b6tc_00b_odBoxOk 2
      ⟨7091, 7155, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1052 :
    b6tc_00b_odBoxOk 2
      ⟨7155, 7219, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1053 :
    b6tc_00b_odBoxOk 2
      ⟨7219, 7283, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1054 :
    b6tc_00b_odBoxOk 2
      ⟨7283, 7347, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1055 :
    b6tc_00b_odBoxOk 2
      ⟨7347, 7411, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1056 :
    b6tc_00b_odBoxOk 2
      ⟨7411, 7475, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1057 :
    b6tc_00b_odBoxOk 2
      ⟨7475, 7539, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1058 :
    b6tc_00b_odBoxOk 2
      ⟨7539, 7603, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1059 :
    b6tc_00b_odBoxOk 2
      ⟨7603, 7667, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1060 :
    b6tc_00b_odBoxOk 2
      ⟨7667, 7731, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1061 :
    b6tc_00b_odBoxOk 2
      ⟨7731, 7795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1062 :
    b6tc_00b_odBoxOk 2
      ⟨7795, 7859, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1063 :
    b6tc_00b_odBoxOk 2
      ⟨7859, 7923, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1064 :
    b6tc_00b_odBoxOk 2
      ⟨7923, 7987, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1065 :
    b6tc_00b_odBoxOk 2
      ⟨7987, 8051, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1066 :
    b6tc_00b_odBoxOk 2
      ⟨8051, 8115, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1067 :
    b6tc_00b_odBoxOk 2
      ⟨8115, 8179, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1068 :
    b6tc_00b_odBoxOk 2
      ⟨8179, 8243, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1069 :
    b6tc_00b_odBoxOk 2
      ⟨8243, 8307, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1070 :
    b6tc_00b_odBoxOk 2
      ⟨8307, 8435, 256, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1071 :
    b6tc_00b_odBoxOk 2
      ⟨8435, 8563, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1072 :
    b6tc_00b_odBoxOk 2
      ⟨8563, 8691, 256, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1073 :
    b6tc_00b_odBoxOk 2
      ⟨8691, 8819, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1074 :
    b6tc_00b_odBoxOk 2
      ⟨8819, 8947, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1075 :
    b6tc_00b_odBoxOk 2
      ⟨8947, 9075, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1076 :
    b6tc_00b_odBoxOk 2
      ⟨9075, 9203, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1077 :
    b6tc_00b_odBoxOk 2
      ⟨9203, 9331, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1078 :
    b6tc_00b_odBoxOk 2
      ⟨9331, 9459, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1079 :
    b6tc_00b_odBoxOk 2
      ⟨9459, 9587, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1080 :
    b6tc_00b_odBoxOk 2
      ⟨9587, 9715, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1081 :
    b6tc_00b_odBoxOk 2
      ⟨9715, 9843, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1082 :
    b6tc_00b_odBoxOk 2
      ⟨9843, 9971, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1083 :
    b6tc_00b_odBoxOk 2
      ⟨9971, 10099, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1084 :
    b6tc_00b_odBoxOk 2
      ⟨10099, 10227, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1085 :
    b6tc_00b_odBoxOk 2
      ⟨10227, 10355, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1086 :
    b6tc_00b_odBoxOk 2
      ⟨10355, 10483, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1087 :
    b6tc_00b_odBoxOk 2
      ⟨10483, 10611, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1088 :
    b6tc_00b_odBoxOk 2
      ⟨10611, 10739, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1089 :
    b6tc_00b_odBoxOk 2
      ⟨10739, 10867, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1090 :
    b6tc_00b_odBoxOk 2
      ⟨10867, 10995, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1091 :
    b6tc_00b_odBoxOk 2
      ⟨10995, 11123, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1092 :
    b6tc_00b_odBoxOk 2
      ⟨11123, 11251, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1093 :
    b6tc_00b_odBoxOk 2
      ⟨11251, 11379, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1094 :
    b6tc_00b_odBoxOk 2
      ⟨11379, 11507, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1095 :
    b6tc_00b_odBoxOk 2
      ⟨11507, 11635, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1096 :
    b6tc_00b_odBoxOk 2
      ⟨11635, 11763, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1097 :
    b6tc_00b_odBoxOk 2
      ⟨11763, 11891, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1098 :
    b6tc_00b_odBoxOk 2
      ⟨11891, 12019, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1099 :
    b6tc_00b_odBoxOk 2
      ⟨12019, 12147, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1100 :
    b6tc_00b_odBoxOk 2
      ⟨12147, 12275, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1101 :
    b6tc_00b_odBoxOk 2
      ⟨12275, 12403, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1102 :
    b6tc_00b_odBoxOk 2
      ⟨12403, 12531, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1103 :
    b6tc_00b_odBoxOk 2
      ⟨12531, 12659, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1104 :
    b6tc_00b_odBoxOk 2
      ⟨12659, 12787, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1105 :
    b6tc_00b_odBoxOk 2
      ⟨12787, 12915, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1106 :
    b6tc_00b_odBoxOk 2
      ⟨12915, 13043, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1107 :
    b6tc_00b_odBoxOk 2
      ⟨13043, 13171, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1108 :
    b6tc_00b_odBoxOk 2
      ⟨13171, 13427, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1109 :
    b6tc_00b_odBoxOk 2
      ⟨13427, 13683, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1110 :
    b6tc_00b_odBoxOk 2
      ⟨13683, 13939, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1111 :
    b6tc_00b_odBoxOk 2
      ⟨13939, 14195, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1112 :
    b6tc_00b_odBoxOk 2
      ⟨14195, 14451, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1113 :
    b6tc_00b_odBoxOk 2
      ⟨14451, 14707, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1114 :
    b6tc_00b_odBoxOk 2
      ⟨14707, 14963, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1115 :
    b6tc_00b_odBoxOk 2
      ⟨29926, 30323, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_1116 :
    b6tc_00b_odBoxOk 2
      ⟨30323, 30720, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      502 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3 1 (b6tc_00b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_59 <|
  hr
private theorem b6tc_00b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      562 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      502 128 (b6tc_00b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_119 <|
  hr
private theorem b6tc_00b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      622 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      562 128 (b6tc_00b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_179 <|
  hr
private theorem b6tc_00b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      682 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      622 128 (b6tc_00b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_239 <|
  hr
private theorem b6tc_00b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      395 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      682 128 (b6tc_00b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_299 <|
  hr
private theorem b6tc_00b_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      867 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      395 64 (b6tc_00b_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_359 <|
  hr
private theorem b6tc_00b_od2_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      1850 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      867 128 (b6tc_00b_od2_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_419 <|
  hr
private theorem b6tc_00b_od2_ok_s7 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      1925 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      1850 256 (b6tc_00b_od2_boxes_c7 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_479 <|
  hr
private theorem b6tc_00b_od2_ok_s8 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2045 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      1925 256 (b6tc_00b_od2_boxes_c8 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_480 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_481 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_482 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_483 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_484 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_485 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_486 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_487 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_488 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_489 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_490 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_491 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_492 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_493 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_494 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_495 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_496 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_497 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_498 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_499 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_500 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_501 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_502 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_503 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_504 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_505 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_506 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_507 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_508 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_509 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_510 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_511 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_512 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_513 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_514 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_515 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_516 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_517 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_518 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_519 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_520 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_521 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_522 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_523 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_524 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_525 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_526 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_527 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_528 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_529 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_530 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_531 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_532 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_533 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_534 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_535 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_536 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_537 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_538 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_539 <|
  hr
private theorem b6tc_00b_od2_ok_s9 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2275 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2045 256 (b6tc_00b_od2_boxes_c9 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_540 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_541 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_542 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_543 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_544 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_545 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_546 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_547 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_548 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_549 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_550 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_551 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_552 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_553 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_554 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_555 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_556 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_557 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_558 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_559 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_560 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_561 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_562 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_563 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_564 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_565 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_566 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_567 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_568 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_569 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_570 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_571 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_572 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_573 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_574 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_575 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_576 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_577 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_578 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_579 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_580 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_581 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_582 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_583 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_584 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_585 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_586 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_587 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_588 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_589 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_590 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_591 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_592 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_593 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_594 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_595 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_596 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_597 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_598 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_599 <|
  hr
private theorem b6tc_00b_od2_ok_s10 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2515 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2275 256 (b6tc_00b_od2_boxes_c10 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_600 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_601 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_602 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_603 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_604 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_605 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_606 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_607 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_608 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_609 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_610 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_611 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_612 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_613 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_614 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_615 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_616 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_617 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_618 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_619 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_620 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_621 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_622 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_623 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_624 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_625 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_626 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_627 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_628 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_629 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_630 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_631 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_632 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_633 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_634 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_635 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_636 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_637 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_638 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_639 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_640 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_641 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_642 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_643 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_644 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_645 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_646 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_647 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_648 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_649 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_650 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_651 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_652 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_653 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_654 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_655 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_656 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_657 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_658 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_659 <|
  hr
private theorem b6tc_00b_od2_ok_s11 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2755 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2515 256 (b6tc_00b_od2_boxes_c11 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_660 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_661 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_662 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_663 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_664 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_665 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_666 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_667 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_668 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_669 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_670 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_671 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_672 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_673 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_674 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_675 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_676 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_677 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_678 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_679 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_680 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_681 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_682 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_683 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_684 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_685 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_686 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_687 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_688 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_689 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_690 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_691 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_692 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_693 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_694 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_695 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_696 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_697 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_698 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_699 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_700 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_701 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_702 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_703 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_704 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_705 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_706 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_707 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_708 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_709 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_710 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_711 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_712 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_713 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_714 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_715 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_716 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_717 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_718 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_719 <|
  hr
private theorem b6tc_00b_od2_ok_s12 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2995 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2755 256 (b6tc_00b_od2_boxes_c12 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_720 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_721 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_722 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_723 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_724 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_725 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_726 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_727 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_728 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_729 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_730 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_731 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_732 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_733 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_734 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_735 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_736 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_737 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_738 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_739 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_740 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_741 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_742 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_743 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_744 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_745 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_746 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_747 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_748 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_749 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_750 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_751 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_752 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_753 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_754 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_755 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_756 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_757 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_758 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_759 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_760 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_761 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_762 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_763 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_764 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_765 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_766 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_767 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_768 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_769 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_770 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_771 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_772 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_773 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_774 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_775 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_776 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_777 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_778 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_779 <|
  hr
private theorem b6tc_00b_od2_ok_s13 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3235 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      2995 256 (b6tc_00b_od2_boxes_c13 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_780 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_781 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_782 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_783 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_784 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_785 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_786 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_787 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_788 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_789 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_790 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_791 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_792 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_793 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_794 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_795 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_796 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_797 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_798 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_799 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_800 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_801 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_802 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_803 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_804 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_805 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_806 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_807 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_808 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_809 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_810 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_811 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_812 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_813 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_814 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_815 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_816 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_817 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_818 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_819 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_820 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_821 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_822 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_823 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_824 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_825 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_826 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_827 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_828 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_829 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_830 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_831 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_832 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_833 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_834 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_835 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_836 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_837 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_838 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_839 <|
  hr
private theorem b6tc_00b_od2_ok_s14 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3483 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3235 256 (b6tc_00b_od2_boxes_c14 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_840 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_841 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_842 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_843 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_844 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_845 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_846 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_847 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_848 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_849 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_850 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_851 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_852 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_853 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_854 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_855 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_856 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_857 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_858 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_859 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_860 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_861 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_862 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_863 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_864 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_865 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_866 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_867 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_868 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_869 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_870 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_871 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_872 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_873 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_874 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_875 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_876 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_877 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_878 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_879 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_880 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_881 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_882 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_883 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_884 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_885 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_886 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_887 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_888 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_889 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_890 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_891 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_892 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_893 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_894 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_895 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_896 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_897 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_898 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_899 <|
  hr
private theorem b6tc_00b_od2_ok_s15 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      4067 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3483 256 (b6tc_00b_od2_boxes_c15 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_900 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_901 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_902 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_903 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_904 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_905 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_906 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_907 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_908 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_909 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_910 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_911 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_912 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_913 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_914 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_915 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_916 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_917 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_918 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_919 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_920 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_921 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_922 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_923 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_924 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_925 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_926 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_927 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_928 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_929 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_930 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_931 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_932 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_933 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_934 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_935 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_936 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_937 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_938 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_939 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_940 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_941 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_942 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_943 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_944 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_945 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_946 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_947 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_948 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_949 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_950 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_951 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_952 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_953 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_954 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_955 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_956 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_957 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_958 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_959 <|
  hr
private theorem b6tc_00b_od2_ok_s16 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      5491 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      4067 256 (b6tc_00b_od2_boxes_c16 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_960 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_961 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_962 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_963 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_964 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_965 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_966 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_967 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_968 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_969 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_970 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_971 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_972 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_973 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_974 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_975 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_976 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_977 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_978 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_979 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_980 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_981 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_982 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_983 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_984 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_985 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_986 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_987 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_988 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_989 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_990 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_991 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_992 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_993 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_994 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_995 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_996 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_997 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_998 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_999 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1000 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1001 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1002 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1003 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1004 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1005 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1006 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1007 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1008 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1009 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1010 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1011 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1012 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1013 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1014 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1015 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1016 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1017 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1018 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1019 <|
  hr
private theorem b6tc_00b_od2_ok_s17 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      9587 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      5491 256 (b6tc_00b_od2_boxes_c17 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1020 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1021 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1022 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1023 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1024 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1025 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1026 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1027 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1028 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1029 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1030 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1031 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1032 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1033 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1034 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1035 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1036 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1037 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1038 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1039 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1040 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1041 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1042 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1043 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1044 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1045 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1046 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1047 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1048 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1049 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1050 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1051 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1052 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1053 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1054 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1055 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1056 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1057 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1058 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1059 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1060 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1061 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1062 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1063 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1064 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1065 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1066 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1067 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1068 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1069 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1070 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1071 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1072 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1073 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1074 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1075 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1076 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1077 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1078 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1079 <|
  hr
private theorem b6tc_00b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      9587 256 b6tc_00b_od2_boxes_c18 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1080 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1081 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1082 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1083 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1084 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1085 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1086 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1087 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1088 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1089 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1090 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1091 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1092 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1093 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1094 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1095 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1096 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1097 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1098 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1099 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od2_1116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tc_00b_od2_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 2
      60 1
      3 1 b6tc_00b_od2_boxes = true :=
  b6tc_00b_od2_ok_s0 <|
  b6tc_00b_od2_ok_s1 <|
  b6tc_00b_od2_ok_s2 <|
  b6tc_00b_od2_ok_s3 <|
  b6tc_00b_od2_ok_s4 <|
  b6tc_00b_od2_ok_s5 <|
  b6tc_00b_od2_ok_s6 <|
  b6tc_00b_od2_ok_s7 <|
  b6tc_00b_od2_ok_s8 <|
  b6tc_00b_od2_ok_s9 <|
  b6tc_00b_od2_ok_s10 <|
  b6tc_00b_od2_ok_s11 <|
  b6tc_00b_od2_ok_s12 <|
  b6tc_00b_od2_ok_s13 <|
  b6tc_00b_od2_ok_s14 <|
  b6tc_00b_od2_ok_s15 <|
  b6tc_00b_od2_ok_s16 <|
  b6tc_00b_od2_ok_s17 <|
  b6tc_00b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
