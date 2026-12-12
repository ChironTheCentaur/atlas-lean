/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.51675]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aaa_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bba_od2_0 :
    m9aaa_07bba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_1 :
    m9aaa_07bba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_2 :
    m9aaa_07bba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_3 :
    m9aaa_07bba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_4 :
    m9aaa_07bba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_5 :
    m9aaa_07bba_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_6 :
    m9aaa_07bba_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_7 :
    m9aaa_07bba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_8 :
    m9aaa_07bba_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_9 :
    m9aaa_07bba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_10 :
    m9aaa_07bba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_11 :
    m9aaa_07bba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_12 :
    m9aaa_07bba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_13 :
    m9aaa_07bba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_14 :
    m9aaa_07bba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_15 :
    m9aaa_07bba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_16 :
    m9aaa_07bba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_17 :
    m9aaa_07bba_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_18 :
    m9aaa_07bba_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_19 :
    m9aaa_07bba_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_20 :
    m9aaa_07bba_odBoxOk 2
      ⟨472, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_21 :
    m9aaa_07bba_odBoxOk 2
      ⟨473, 474, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_22 :
    m9aaa_07bba_odBoxOk 2
      ⟨474, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_23 :
    m9aaa_07bba_odBoxOk 2
      ⟨475, 476, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_24 :
    m9aaa_07bba_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_25 :
    m9aaa_07bba_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_26 :
    m9aaa_07bba_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_27 :
    m9aaa_07bba_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_28 :
    m9aaa_07bba_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_29 :
    m9aaa_07bba_odBoxOk 2
      ⟨481, 482, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_30 :
    m9aaa_07bba_odBoxOk 2
      ⟨482, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_31 :
    m9aaa_07bba_odBoxOk 2
      ⟨483, 484, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_32 :
    m9aaa_07bba_odBoxOk 2
      ⟨484, 485, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_33 :
    m9aaa_07bba_odBoxOk 2
      ⟨485, 486, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_34 :
    m9aaa_07bba_odBoxOk 2
      ⟨486, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_35 :
    m9aaa_07bba_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_36 :
    m9aaa_07bba_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_37 :
    m9aaa_07bba_odBoxOk 2
      ⟨489, 491, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_38 :
    m9aaa_07bba_odBoxOk 2
      ⟨491, 493, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_39 :
    m9aaa_07bba_odBoxOk 2
      ⟨493, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_40 :
    m9aaa_07bba_odBoxOk 2
      ⟨495, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_41 :
    m9aaa_07bba_odBoxOk 2
      ⟨497, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_42 :
    m9aaa_07bba_odBoxOk 2
      ⟨499, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_43 :
    m9aaa_07bba_odBoxOk 2
      ⟨501, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_44 :
    m9aaa_07bba_odBoxOk 2
      ⟨503, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_45 :
    m9aaa_07bba_odBoxOk 2
      ⟨505, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_46 :
    m9aaa_07bba_odBoxOk 2
      ⟨507, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_47 :
    m9aaa_07bba_odBoxOk 2
      ⟨509, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_48 :
    m9aaa_07bba_odBoxOk 2
      ⟨511, 513, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_49 :
    m9aaa_07bba_odBoxOk 2
      ⟨513, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_50 :
    m9aaa_07bba_odBoxOk 2
      ⟨515, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_51 :
    m9aaa_07bba_odBoxOk 2
      ⟨517, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_52 :
    m9aaa_07bba_odBoxOk 2
      ⟨519, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_53 :
    m9aaa_07bba_odBoxOk 2
      ⟨521, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_54 :
    m9aaa_07bba_odBoxOk 2
      ⟨523, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_55 :
    m9aaa_07bba_odBoxOk 2
      ⟨525, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_56 :
    m9aaa_07bba_odBoxOk 2
      ⟨527, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_57 :
    m9aaa_07bba_odBoxOk 2
      ⟨529, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_58 :
    m9aaa_07bba_odBoxOk 2
      ⟨531, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_59 :
    m9aaa_07bba_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_60 :
    m9aaa_07bba_odBoxOk 2
      ⟨535, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_61 :
    m9aaa_07bba_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_62 :
    m9aaa_07bba_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_63 :
    m9aaa_07bba_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_64 :
    m9aaa_07bba_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_65 :
    m9aaa_07bba_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_66 :
    m9aaa_07bba_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_67 :
    m9aaa_07bba_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_68 :
    m9aaa_07bba_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_69 :
    m9aaa_07bba_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_70 :
    m9aaa_07bba_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_71 :
    m9aaa_07bba_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_72 :
    m9aaa_07bba_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_73 :
    m9aaa_07bba_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_74 :
    m9aaa_07bba_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_75 :
    m9aaa_07bba_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_76 :
    m9aaa_07bba_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_77 :
    m9aaa_07bba_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_78 :
    m9aaa_07bba_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_79 :
    m9aaa_07bba_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_80 :
    m9aaa_07bba_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_81 :
    m9aaa_07bba_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_82 :
    m9aaa_07bba_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_83 :
    m9aaa_07bba_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_84 :
    m9aaa_07bba_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_85 :
    m9aaa_07bba_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_86 :
    m9aaa_07bba_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_87 :
    m9aaa_07bba_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_88 :
    m9aaa_07bba_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_89 :
    m9aaa_07bba_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_90 :
    m9aaa_07bba_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_91 :
    m9aaa_07bba_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_92 :
    m9aaa_07bba_odBoxOk 2
      ⟨285, 286, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_93 :
    m9aaa_07bba_odBoxOk 2
      ⟨286, 287, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_94 :
    m9aaa_07bba_odBoxOk 2
      ⟨287, 288, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_95 :
    m9aaa_07bba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_96 :
    m9aaa_07bba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_97 :
    m9aaa_07bba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_98 :
    m9aaa_07bba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_99 :
    m9aaa_07bba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_100 :
    m9aaa_07bba_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_101 :
    m9aaa_07bba_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_102 :
    m9aaa_07bba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_103 :
    m9aaa_07bba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_104 :
    m9aaa_07bba_odBoxOk 2
      ⟨297, 298, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_105 :
    m9aaa_07bba_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_106 :
    m9aaa_07bba_odBoxOk 2
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_107 :
    m9aaa_07bba_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_108 :
    m9aaa_07bba_odBoxOk 2
      ⟨301, 302, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_109 :
    m9aaa_07bba_odBoxOk 2
      ⟨151, 152, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_110 :
    m9aaa_07bba_odBoxOk 2
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_111 :
    m9aaa_07bba_odBoxOk 2
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_112 :
    m9aaa_07bba_odBoxOk 2
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_113 :
    m9aaa_07bba_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_114 :
    m9aaa_07bba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_115 :
    m9aaa_07bba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_116 :
    m9aaa_07bba_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_117 :
    m9aaa_07bba_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_118 :
    m9aaa_07bba_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_119 :
    m9aaa_07bba_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_120 :
    m9aaa_07bba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_121 :
    m9aaa_07bba_odBoxOk 2
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_122 :
    m9aaa_07bba_odBoxOk 2
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_123 :
    m9aaa_07bba_odBoxOk 2
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_124 :
    m9aaa_07bba_odBoxOk 2
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_125 :
    m9aaa_07bba_odBoxOk 2
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_126 :
    m9aaa_07bba_odBoxOk 2
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_127 :
    m9aaa_07bba_odBoxOk 2
      ⟨169, 170, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_128 :
    m9aaa_07bba_odBoxOk 2
      ⟨170, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_129 :
    m9aaa_07bba_odBoxOk 2
      ⟨171, 172, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_130 :
    m9aaa_07bba_odBoxOk 2
      ⟨172, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_131 :
    m9aaa_07bba_odBoxOk 2
      ⟨173, 174, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_132 :
    m9aaa_07bba_odBoxOk 2
      ⟨174, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_133 :
    m9aaa_07bba_odBoxOk 2
      ⟨175, 176, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_134 :
    m9aaa_07bba_odBoxOk 2
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_135 :
    m9aaa_07bba_odBoxOk 2
      ⟨177, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_136 :
    m9aaa_07bba_odBoxOk 2
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_137 :
    m9aaa_07bba_odBoxOk 2
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_138 :
    m9aaa_07bba_odBoxOk 2
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_139 :
    m9aaa_07bba_odBoxOk 2
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_140 :
    m9aaa_07bba_odBoxOk 2
      ⟨187, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_141 :
    m9aaa_07bba_odBoxOk 2
      ⟨189, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_142 :
    m9aaa_07bba_odBoxOk 2
      ⟨191, 193, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_143 :
    m9aaa_07bba_odBoxOk 2
      ⟨193, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_144 :
    m9aaa_07bba_odBoxOk 2
      ⟨195, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_145 :
    m9aaa_07bba_odBoxOk 2
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_146 :
    m9aaa_07bba_odBoxOk 2
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_147 :
    m9aaa_07bba_odBoxOk 2
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_148 :
    m9aaa_07bba_odBoxOk 2
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_149 :
    m9aaa_07bba_odBoxOk 2
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_150 :
    m9aaa_07bba_odBoxOk 2
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_151 :
    m9aaa_07bba_odBoxOk 2
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_152 :
    m9aaa_07bba_odBoxOk 2
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_153 :
    m9aaa_07bba_odBoxOk 2
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_154 :
    m9aaa_07bba_odBoxOk 2
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_155 :
    m9aaa_07bba_odBoxOk 2
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_156 :
    m9aaa_07bba_odBoxOk 2
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_157 :
    m9aaa_07bba_odBoxOk 2
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_158 :
    m9aaa_07bba_odBoxOk 2
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_159 :
    m9aaa_07bba_odBoxOk 2
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_160 :
    m9aaa_07bba_odBoxOk 2
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_161 :
    m9aaa_07bba_odBoxOk 2
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_162 :
    m9aaa_07bba_odBoxOk 2
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_163 :
    m9aaa_07bba_odBoxOk 2
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_164 :
    m9aaa_07bba_odBoxOk 2
      ⟨235, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_165 :
    m9aaa_07bba_odBoxOk 2
      ⟨237, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_166 :
    m9aaa_07bba_odBoxOk 2
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_167 :
    m9aaa_07bba_odBoxOk 2
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_168 :
    m9aaa_07bba_odBoxOk 2
      ⟨243, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_169 :
    m9aaa_07bba_odBoxOk 2
      ⟨245, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_170 :
    m9aaa_07bba_odBoxOk 2
      ⟨247, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_171 :
    m9aaa_07bba_odBoxOk 2
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_172 :
    m9aaa_07bba_odBoxOk 2
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_173 :
    m9aaa_07bba_odBoxOk 2
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_174 :
    m9aaa_07bba_odBoxOk 2
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_175 :
    m9aaa_07bba_odBoxOk 2
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_176 :
    m9aaa_07bba_odBoxOk 2
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_177 :
    m9aaa_07bba_odBoxOk 2
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_178 :
    m9aaa_07bba_odBoxOk 2
      ⟨263, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_179 :
    m9aaa_07bba_odBoxOk 2
      ⟨267, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_180 :
    m9aaa_07bba_odBoxOk 2
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_181 :
    m9aaa_07bba_odBoxOk 2
      ⟨275, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_182 :
    m9aaa_07bba_odBoxOk 2
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_183 :
    m9aaa_07bba_odBoxOk 2
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_184 :
    m9aaa_07bba_odBoxOk 2
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_185 :
    m9aaa_07bba_odBoxOk 2
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_186 :
    m9aaa_07bba_odBoxOk 2
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_187 :
    m9aaa_07bba_odBoxOk 2
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_188 :
    m9aaa_07bba_odBoxOk 2
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_189 :
    m9aaa_07bba_odBoxOk 2
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_190 :
    m9aaa_07bba_odBoxOk 2
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_191 :
    m9aaa_07bba_odBoxOk 2
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_192 :
    m9aaa_07bba_odBoxOk 2
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_193 :
    m9aaa_07bba_odBoxOk 2
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_194 :
    m9aaa_07bba_odBoxOk 2
      ⟨327, 331, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_195 :
    m9aaa_07bba_odBoxOk 2
      ⟨331, 335, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_196 :
    m9aaa_07bba_odBoxOk 2
      ⟨335, 339, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_197 :
    m9aaa_07bba_odBoxOk 2
      ⟨339, 343, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_198 :
    m9aaa_07bba_odBoxOk 2
      ⟨343, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_199 :
    m9aaa_07bba_odBoxOk 2
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_200 :
    m9aaa_07bba_odBoxOk 2
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_201 :
    m9aaa_07bba_odBoxOk 2
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_202 :
    m9aaa_07bba_odBoxOk 2
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_203 :
    m9aaa_07bba_odBoxOk 2
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_204 :
    m9aaa_07bba_odBoxOk 2
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_205 :
    m9aaa_07bba_odBoxOk 2
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_206 :
    m9aaa_07bba_odBoxOk 2
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_207 :
    m9aaa_07bba_odBoxOk 2
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_208 :
    m9aaa_07bba_odBoxOk 2
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_209 :
    m9aaa_07bba_odBoxOk 2
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_210 :
    m9aaa_07bba_odBoxOk 2
      ⟨439, 447, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_211 :
    m9aaa_07bba_odBoxOk 2
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_212 :
    m9aaa_07bba_odBoxOk 2
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_213 :
    m9aaa_07bba_odBoxOk 2
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_214 :
    m9aaa_07bba_odBoxOk 2
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_215 :
    m9aaa_07bba_odBoxOk 2
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_216 :
    m9aaa_07bba_odBoxOk 2
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_217 :
    m9aaa_07bba_odBoxOk 2
      ⟨495, 511, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_218 :
    m9aaa_07bba_odBoxOk 2
      ⟨511, 527, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_219 :
    m9aaa_07bba_odBoxOk 2
      ⟨527, 543, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_220 :
    m9aaa_07bba_odBoxOk 2
      ⟨543, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_221 :
    m9aaa_07bba_odBoxOk 2
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_222 :
    m9aaa_07bba_odBoxOk 2
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_223 :
    m9aaa_07bba_odBoxOk 2
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_224 :
    m9aaa_07bba_odBoxOk 2
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_225 :
    m9aaa_07bba_odBoxOk 2
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_226 :
    m9aaa_07bba_odBoxOk 2
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_227 :
    m9aaa_07bba_odBoxOk 2
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_228 :
    m9aaa_07bba_odBoxOk 2
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_229 :
    m9aaa_07bba_odBoxOk 2
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_230 :
    m9aaa_07bba_odBoxOk 2
      ⟨703, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_231 :
    m9aaa_07bba_odBoxOk 2
      ⟨719, 735, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_232 :
    m9aaa_07bba_odBoxOk 2
      ⟨735, 751, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_233 :
    m9aaa_07bba_odBoxOk 2
      ⟨751, 767, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_234 :
    m9aaa_07bba_odBoxOk 2
      ⟨767, 799, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_235 :
    m9aaa_07bba_odBoxOk 2
      ⟨799, 831, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_236 :
    m9aaa_07bba_odBoxOk 2
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_237 :
    m9aaa_07bba_odBoxOk 2
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_238 :
    m9aaa_07bba_odBoxOk 2
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_239 :
    m9aaa_07bba_odBoxOk 2
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_240 :
    m9aaa_07bba_odBoxOk 2
      ⟨959, 991, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_241 :
    m9aaa_07bba_odBoxOk 2
      ⟨991, 1023, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_242 :
    m9aaa_07bba_odBoxOk 2
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_243 :
    m9aaa_07bba_odBoxOk 2
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_244 :
    m9aaa_07bba_odBoxOk 2
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_245 :
    m9aaa_07bba_odBoxOk 2
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_246 :
    m9aaa_07bba_odBoxOk 2
      ⟨1151, 1183, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_247 :
    m9aaa_07bba_odBoxOk 2
      ⟨1183, 1215, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_248 :
    m9aaa_07bba_odBoxOk 2
      ⟨1215, 1247, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_249 :
    m9aaa_07bba_odBoxOk 2
      ⟨1247, 1279, 32, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_250 :
    m9aaa_07bba_odBoxOk 2
      ⟨1279, 1311, 32, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_251 :
    m9aaa_07bba_odBoxOk 2
      ⟨1311, 1375, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_252 :
    m9aaa_07bba_odBoxOk 2
      ⟨1375, 1439, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_253 :
    m9aaa_07bba_odBoxOk 2
      ⟨2878, 2975, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_254 :
    m9aaa_07bba_odBoxOk 2
      ⟨2975, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      535 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      3 1 (m9aaa_07bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_59 <|
  hr
private theorem m9aaa_07bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      162 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      535 128 (m9aaa_07bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_119 <|
  hr
private theorem m9aaa_07bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      271 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      162 32 (m9aaa_07bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_179 <|
  hr
private theorem m9aaa_07bba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      959 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      271 32 (m9aaa_07bba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_239 <|
  hr
private theorem m9aaa_07bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      959 32 m9aaa_07bba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od2_254 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 2
      48 1
      3 1 m9aaa_07bba_od2_boxes = true :=
  m9aaa_07bba_od2_ok_s0 <|
  m9aaa_07bba_od2_ok_s1 <|
  m9aaa_07bba_od2_ok_s2 <|
  m9aaa_07bba_od2_ok_s3 <|
  m9aaa_07bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
