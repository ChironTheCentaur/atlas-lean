/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7ba_17bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbbb_od2_0 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_1 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_2 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_3 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_4 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_5 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨107, 108, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_6 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_7 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_8 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_9 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨222, 223, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_10 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨223, 224, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_11 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨224, 225, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_12 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨225, 226, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_13 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_14 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨453, 454, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_15 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨454, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_16 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨455, 456, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_17 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨456, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_18 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨457, 458, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_19 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨458, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_20 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨459, 460, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_21 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_22 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨461, 463, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_23 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨463, 465, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_24 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨465, 467, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_25 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨467, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_26 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨469, 471, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_27 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨471, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_28 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨473, 475, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_29 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨475, 477, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_30 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨477, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_31 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨479, 481, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_32 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨481, 483, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_33 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨483, 485, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_34 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨485, 487, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_35 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨487, 489, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_36 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨489, 491, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_37 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨491, 493, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_38 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨493, 495, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_39 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨495, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_40 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨497, 499, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_41 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨499, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_42 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨501, 503, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_43 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨503, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_44 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨505, 507, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_45 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨507, 509, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_46 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨509, 511, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_47 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨511, 513, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_48 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨513, 515, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_49 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨515, 517, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_50 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨517, 519, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_51 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨519, 521, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_52 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨521, 523, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_53 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨523, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_54 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨525, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_55 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨527, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_56 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨529, 531, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_57 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨531, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_58 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_59 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_60 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_61 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_62 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_63 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_64 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_65 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_66 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_67 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_68 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_69 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_70 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_71 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨547, 548, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_72 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨548, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_73 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨549, 550, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_74 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨550, 551, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_75 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_76 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_77 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_78 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_79 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_80 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_81 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_82 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_83 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_84 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_85 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_86 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨283, 284, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_87 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_88 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_89 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨286, 287, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_90 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨287, 288, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_91 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_92 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨289, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_93 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨291, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_94 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_95 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_96 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_97 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_98 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_99 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨303, 305, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_100 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨305, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_101 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_102 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_103 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨311, 313, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_104 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨313, 315, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_105 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨315, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_106 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨319, 323, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_107 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_108 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_109 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_110 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_111 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_112 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_113 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_114 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_115 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_116 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_117 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_118 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_119 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_120 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_121 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨379, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_122 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨383, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_123 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨387, 391, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_124 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨391, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_125 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨395, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_126 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨399, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_127 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨403, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_128 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨407, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_129 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨411, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_130 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨415, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_131 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨419, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_132 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨423, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_133 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨427, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_134 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨431, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_135 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨435, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_136 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨439, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_137 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨443, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_138 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨447, 451, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_139 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨451, 455, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_140 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨455, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_141 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨459, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_142 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨463, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_143 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨467, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_144 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨471, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_145 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨475, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_146 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨483, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_147 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨491, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_148 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨499, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_149 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨507, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_150 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨515, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_151 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨523, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_152 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_153 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_154 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_155 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_156 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_157 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_158 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_159 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_160 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_161 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨603, 611, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_162 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_163 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨619, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_164 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_165 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_166 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨643, 651, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_167 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨651, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_168 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨667, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_169 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨683, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_170 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨699, 715, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_171 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨715, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_172 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨731, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_173 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨747, 763, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_174 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨763, 779, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_175 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨779, 795, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_176 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨795, 811, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_177 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨811, 827, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_178 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨827, 843, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_179 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨843, 859, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_180 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨859, 875, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_181 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨875, 891, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_182 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨891, 923, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_183 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨923, 955, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_184 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨955, 987, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_185 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨987, 1019, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_186 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1019, 1051, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_187 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1051, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_188 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1083, 1115, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_189 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1115, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_190 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1147, 1179, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_191 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1179, 1211, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_192 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1211, 1243, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_193 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1243, 1275, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_194 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1275, 1307, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_195 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1307, 1371, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_196 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1371, 1435, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_197 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1435, 1499, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_198 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1499, 1563, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_199 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1563, 1627, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_200 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1627, 1691, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_201 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1691, 1755, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_202 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1755, 1819, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_203 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1819, 1883, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_204 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1883, 1947, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_205 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨1947, 2011, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_206 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2011, 2075, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_207 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2075, 2139, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_208 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2139, 2267, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_209 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2267, 2395, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_210 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2395, 2523, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_211 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2523, 2651, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_212 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2651, 2779, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_213 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2779, 2907, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_214 :
    m7ba_17bbbbb_odBoxOk 2
      ⟨2907, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      536 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      3 1 (m7ba_17bbbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_59 <|
  hr
private theorem m7ba_17bbbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      375 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      536 128 (m7ba_17bbbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_119 <|
  hr
private theorem m7ba_17bbbbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      859 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      375 64 (m7ba_17bbbbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_179 <|
  hr
private theorem m7ba_17bbbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      859 64 m7ba_17bbbbb_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od2_214 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 2
      48 1
      3 1 m7ba_17bbbbb_od2_boxes = true :=
  m7ba_17bbbbb_od2_ok_s0 <|
  m7ba_17bbbbb_od2_ok_s1 <|
  m7ba_17bbbbb_od2_ok_s2 <|
  m7ba_17bbbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
