/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC06bbaaCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.516875]x[1.377,1.37725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sc_06bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_06bbaa_od2_0 :
    m9sc_06bbaa_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_1 :
    m9sc_06bbaa_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_2 :
    m9sc_06bbaa_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_3 :
    m9sc_06bbaa_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_4 :
    m9sc_06bbaa_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_5 :
    m9sc_06bbaa_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_6 :
    m9sc_06bbaa_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_7 :
    m9sc_06bbaa_odBoxOk 2
      ⟨112, 113, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_8 :
    m9sc_06bbaa_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_9 :
    m9sc_06bbaa_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_10 :
    m9sc_06bbaa_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_11 :
    m9sc_06bbaa_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_12 :
    m9sc_06bbaa_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_13 :
    m9sc_06bbaa_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_14 :
    m9sc_06bbaa_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_15 :
    m9sc_06bbaa_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_16 :
    m9sc_06bbaa_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_17 :
    m9sc_06bbaa_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_18 :
    m9sc_06bbaa_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_19 :
    m9sc_06bbaa_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_20 :
    m9sc_06bbaa_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_21 :
    m9sc_06bbaa_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_22 :
    m9sc_06bbaa_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_23 :
    m9sc_06bbaa_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_24 :
    m9sc_06bbaa_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_25 :
    m9sc_06bbaa_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_26 :
    m9sc_06bbaa_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_27 :
    m9sc_06bbaa_odBoxOk 2
      ⟨489, 490, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_28 :
    m9sc_06bbaa_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_29 :
    m9sc_06bbaa_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_30 :
    m9sc_06bbaa_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_31 :
    m9sc_06bbaa_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_32 :
    m9sc_06bbaa_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_33 :
    m9sc_06bbaa_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_34 :
    m9sc_06bbaa_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_35 :
    m9sc_06bbaa_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_36 :
    m9sc_06bbaa_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_37 :
    m9sc_06bbaa_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_38 :
    m9sc_06bbaa_odBoxOk 2
      ⟨500, 501, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_39 :
    m9sc_06bbaa_odBoxOk 2
      ⟨501, 502, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_40 :
    m9sc_06bbaa_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_41 :
    m9sc_06bbaa_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_42 :
    m9sc_06bbaa_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_43 :
    m9sc_06bbaa_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_44 :
    m9sc_06bbaa_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_45 :
    m9sc_06bbaa_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_46 :
    m9sc_06bbaa_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_47 :
    m9sc_06bbaa_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_48 :
    m9sc_06bbaa_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_49 :
    m9sc_06bbaa_odBoxOk 2
      ⟨511, 512, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_50 :
    m9sc_06bbaa_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_51 :
    m9sc_06bbaa_odBoxOk 2
      ⟨513, 514, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_52 :
    m9sc_06bbaa_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_53 :
    m9sc_06bbaa_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_54 :
    m9sc_06bbaa_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_55 :
    m9sc_06bbaa_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_56 :
    m9sc_06bbaa_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_57 :
    m9sc_06bbaa_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_58 :
    m9sc_06bbaa_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_59 :
    m9sc_06bbaa_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_60 :
    m9sc_06bbaa_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_61 :
    m9sc_06bbaa_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_62 :
    m9sc_06bbaa_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_63 :
    m9sc_06bbaa_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_64 :
    m9sc_06bbaa_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_65 :
    m9sc_06bbaa_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_66 :
    m9sc_06bbaa_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_67 :
    m9sc_06bbaa_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_68 :
    m9sc_06bbaa_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_69 :
    m9sc_06bbaa_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_70 :
    m9sc_06bbaa_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_71 :
    m9sc_06bbaa_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_72 :
    m9sc_06bbaa_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_73 :
    m9sc_06bbaa_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_74 :
    m9sc_06bbaa_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_75 :
    m9sc_06bbaa_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_76 :
    m9sc_06bbaa_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_77 :
    m9sc_06bbaa_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_78 :
    m9sc_06bbaa_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_79 :
    m9sc_06bbaa_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_80 :
    m9sc_06bbaa_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_81 :
    m9sc_06bbaa_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_82 :
    m9sc_06bbaa_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_83 :
    m9sc_06bbaa_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_84 :
    m9sc_06bbaa_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_85 :
    m9sc_06bbaa_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_86 :
    m9sc_06bbaa_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_87 :
    m9sc_06bbaa_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_88 :
    m9sc_06bbaa_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_89 :
    m9sc_06bbaa_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_90 :
    m9sc_06bbaa_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_91 :
    m9sc_06bbaa_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_92 :
    m9sc_06bbaa_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_93 :
    m9sc_06bbaa_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_94 :
    m9sc_06bbaa_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_95 :
    m9sc_06bbaa_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_96 :
    m9sc_06bbaa_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_97 :
    m9sc_06bbaa_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_98 :
    m9sc_06bbaa_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_99 :
    m9sc_06bbaa_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_100 :
    m9sc_06bbaa_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_101 :
    m9sc_06bbaa_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_102 :
    m9sc_06bbaa_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_103 :
    m9sc_06bbaa_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_104 :
    m9sc_06bbaa_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_105 :
    m9sc_06bbaa_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_106 :
    m9sc_06bbaa_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_107 :
    m9sc_06bbaa_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_108 :
    m9sc_06bbaa_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_109 :
    m9sc_06bbaa_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_110 :
    m9sc_06bbaa_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_111 :
    m9sc_06bbaa_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_112 :
    m9sc_06bbaa_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_113 :
    m9sc_06bbaa_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_114 :
    m9sc_06bbaa_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_115 :
    m9sc_06bbaa_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_116 :
    m9sc_06bbaa_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_117 :
    m9sc_06bbaa_odBoxOk 2
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_118 :
    m9sc_06bbaa_odBoxOk 2
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_119 :
    m9sc_06bbaa_odBoxOk 2
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_120 :
    m9sc_06bbaa_odBoxOk 2
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_121 :
    m9sc_06bbaa_odBoxOk 2
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_122 :
    m9sc_06bbaa_odBoxOk 2
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_123 :
    m9sc_06bbaa_odBoxOk 2
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_124 :
    m9sc_06bbaa_odBoxOk 2
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_125 :
    m9sc_06bbaa_odBoxOk 2
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_126 :
    m9sc_06bbaa_odBoxOk 2
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_127 :
    m9sc_06bbaa_odBoxOk 2
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_128 :
    m9sc_06bbaa_odBoxOk 2
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_129 :
    m9sc_06bbaa_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_130 :
    m9sc_06bbaa_odBoxOk 2
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_131 :
    m9sc_06bbaa_odBoxOk 2
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_132 :
    m9sc_06bbaa_odBoxOk 2
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_133 :
    m9sc_06bbaa_odBoxOk 2
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_134 :
    m9sc_06bbaa_odBoxOk 2
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_135 :
    m9sc_06bbaa_odBoxOk 2
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_136 :
    m9sc_06bbaa_odBoxOk 2
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_137 :
    m9sc_06bbaa_odBoxOk 2
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_138 :
    m9sc_06bbaa_odBoxOk 2
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_139 :
    m9sc_06bbaa_odBoxOk 2
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_140 :
    m9sc_06bbaa_odBoxOk 2
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_141 :
    m9sc_06bbaa_odBoxOk 2
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_142 :
    m9sc_06bbaa_odBoxOk 2
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_143 :
    m9sc_06bbaa_odBoxOk 2
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_144 :
    m9sc_06bbaa_odBoxOk 2
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_145 :
    m9sc_06bbaa_odBoxOk 2
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_146 :
    m9sc_06bbaa_odBoxOk 2
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_147 :
    m9sc_06bbaa_odBoxOk 2
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_148 :
    m9sc_06bbaa_odBoxOk 2
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_149 :
    m9sc_06bbaa_odBoxOk 2
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_150 :
    m9sc_06bbaa_odBoxOk 2
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_151 :
    m9sc_06bbaa_odBoxOk 2
      ⟨613, 614, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_152 :
    m9sc_06bbaa_odBoxOk 2
      ⟨307, 308, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_153 :
    m9sc_06bbaa_odBoxOk 2
      ⟨308, 309, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_154 :
    m9sc_06bbaa_odBoxOk 2
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_155 :
    m9sc_06bbaa_odBoxOk 2
      ⟨310, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_156 :
    m9sc_06bbaa_odBoxOk 2
      ⟨311, 312, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_157 :
    m9sc_06bbaa_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_158 :
    m9sc_06bbaa_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_159 :
    m9sc_06bbaa_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_160 :
    m9sc_06bbaa_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_161 :
    m9sc_06bbaa_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_162 :
    m9sc_06bbaa_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_163 :
    m9sc_06bbaa_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_164 :
    m9sc_06bbaa_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_165 :
    m9sc_06bbaa_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_166 :
    m9sc_06bbaa_odBoxOk 2
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_167 :
    m9sc_06bbaa_odBoxOk 2
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_168 :
    m9sc_06bbaa_odBoxOk 2
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_169 :
    m9sc_06bbaa_odBoxOk 2
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_170 :
    m9sc_06bbaa_odBoxOk 2
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_171 :
    m9sc_06bbaa_odBoxOk 2
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_172 :
    m9sc_06bbaa_odBoxOk 2
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_173 :
    m9sc_06bbaa_odBoxOk 2
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_174 :
    m9sc_06bbaa_odBoxOk 2
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_175 :
    m9sc_06bbaa_odBoxOk 2
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_176 :
    m9sc_06bbaa_odBoxOk 2
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_177 :
    m9sc_06bbaa_odBoxOk 2
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_178 :
    m9sc_06bbaa_odBoxOk 2
      ⟨333, 334, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_179 :
    m9sc_06bbaa_odBoxOk 2
      ⟨334, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_180 :
    m9sc_06bbaa_odBoxOk 2
      ⟨335, 336, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_181 :
    m9sc_06bbaa_odBoxOk 2
      ⟨336, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_182 :
    m9sc_06bbaa_odBoxOk 2
      ⟨337, 338, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_183 :
    m9sc_06bbaa_odBoxOk 2
      ⟨338, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_184 :
    m9sc_06bbaa_odBoxOk 2
      ⟨339, 340, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_185 :
    m9sc_06bbaa_odBoxOk 2
      ⟨340, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_186 :
    m9sc_06bbaa_odBoxOk 2
      ⟨341, 343, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_187 :
    m9sc_06bbaa_odBoxOk 2
      ⟨343, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_188 :
    m9sc_06bbaa_odBoxOk 2
      ⟨345, 347, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_189 :
    m9sc_06bbaa_odBoxOk 2
      ⟨347, 349, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_190 :
    m9sc_06bbaa_odBoxOk 2
      ⟨349, 351, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_191 :
    m9sc_06bbaa_odBoxOk 2
      ⟨351, 353, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_192 :
    m9sc_06bbaa_odBoxOk 2
      ⟨353, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_193 :
    m9sc_06bbaa_odBoxOk 2
      ⟨355, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_194 :
    m9sc_06bbaa_odBoxOk 2
      ⟨357, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_195 :
    m9sc_06bbaa_odBoxOk 2
      ⟨359, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_196 :
    m9sc_06bbaa_odBoxOk 2
      ⟨361, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_197 :
    m9sc_06bbaa_odBoxOk 2
      ⟨363, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_198 :
    m9sc_06bbaa_odBoxOk 2
      ⟨365, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_199 :
    m9sc_06bbaa_odBoxOk 2
      ⟨367, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_200 :
    m9sc_06bbaa_odBoxOk 2
      ⟨369, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_201 :
    m9sc_06bbaa_odBoxOk 2
      ⟨371, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_202 :
    m9sc_06bbaa_odBoxOk 2
      ⟨373, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_203 :
    m9sc_06bbaa_odBoxOk 2
      ⟨375, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_204 :
    m9sc_06bbaa_odBoxOk 2
      ⟨377, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_205 :
    m9sc_06bbaa_odBoxOk 2
      ⟨379, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_206 :
    m9sc_06bbaa_odBoxOk 2
      ⟨381, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_207 :
    m9sc_06bbaa_odBoxOk 2
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_208 :
    m9sc_06bbaa_odBoxOk 2
      ⟨385, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_209 :
    m9sc_06bbaa_odBoxOk 2
      ⟨387, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_210 :
    m9sc_06bbaa_odBoxOk 2
      ⟨389, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_211 :
    m9sc_06bbaa_odBoxOk 2
      ⟨391, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_212 :
    m9sc_06bbaa_odBoxOk 2
      ⟨393, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_213 :
    m9sc_06bbaa_odBoxOk 2
      ⟨395, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_214 :
    m9sc_06bbaa_odBoxOk 2
      ⟨397, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_215 :
    m9sc_06bbaa_odBoxOk 2
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_216 :
    m9sc_06bbaa_odBoxOk 2
      ⟨401, 403, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_217 :
    m9sc_06bbaa_odBoxOk 2
      ⟨403, 405, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_218 :
    m9sc_06bbaa_odBoxOk 2
      ⟨405, 407, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_219 :
    m9sc_06bbaa_odBoxOk 2
      ⟨407, 409, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_220 :
    m9sc_06bbaa_odBoxOk 2
      ⟨409, 411, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_221 :
    m9sc_06bbaa_odBoxOk 2
      ⟨411, 413, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_222 :
    m9sc_06bbaa_odBoxOk 2
      ⟨413, 414, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_223 :
    m9sc_06bbaa_odBoxOk 2
      ⟨414, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_224 :
    m9sc_06bbaa_odBoxOk 2
      ⟨415, 416, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_225 :
    m9sc_06bbaa_odBoxOk 2
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_226 :
    m9sc_06bbaa_odBoxOk 2
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_227 :
    m9sc_06bbaa_odBoxOk 2
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_228 :
    m9sc_06bbaa_odBoxOk 2
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_229 :
    m9sc_06bbaa_odBoxOk 2
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_230 :
    m9sc_06bbaa_odBoxOk 2
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_231 :
    m9sc_06bbaa_odBoxOk 2
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_232 :
    m9sc_06bbaa_odBoxOk 2
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_233 :
    m9sc_06bbaa_odBoxOk 2
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_234 :
    m9sc_06bbaa_odBoxOk 2
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_235 :
    m9sc_06bbaa_odBoxOk 2
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_236 :
    m9sc_06bbaa_odBoxOk 2
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_237 :
    m9sc_06bbaa_odBoxOk 2
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_238 :
    m9sc_06bbaa_odBoxOk 2
      ⟨429, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_239 :
    m9sc_06bbaa_odBoxOk 2
      ⟨431, 433, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_240 :
    m9sc_06bbaa_odBoxOk 2
      ⟨433, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_241 :
    m9sc_06bbaa_odBoxOk 2
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_242 :
    m9sc_06bbaa_odBoxOk 2
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_243 :
    m9sc_06bbaa_odBoxOk 2
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_244 :
    m9sc_06bbaa_odBoxOk 2
      ⟨441, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_245 :
    m9sc_06bbaa_odBoxOk 2
      ⟨443, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_246 :
    m9sc_06bbaa_odBoxOk 2
      ⟨445, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_247 :
    m9sc_06bbaa_odBoxOk 2
      ⟨447, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_248 :
    m9sc_06bbaa_odBoxOk 2
      ⟨449, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_249 :
    m9sc_06bbaa_odBoxOk 2
      ⟨451, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_250 :
    m9sc_06bbaa_odBoxOk 2
      ⟨453, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_251 :
    m9sc_06bbaa_odBoxOk 2
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_252 :
    m9sc_06bbaa_odBoxOk 2
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_253 :
    m9sc_06bbaa_odBoxOk 2
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_254 :
    m9sc_06bbaa_odBoxOk 2
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_255 :
    m9sc_06bbaa_odBoxOk 2
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_256 :
    m9sc_06bbaa_odBoxOk 2
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_257 :
    m9sc_06bbaa_odBoxOk 2
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_258 :
    m9sc_06bbaa_odBoxOk 2
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_259 :
    m9sc_06bbaa_odBoxOk 2
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_260 :
    m9sc_06bbaa_odBoxOk 2
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_261 :
    m9sc_06bbaa_odBoxOk 2
      ⟨475, 479, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_262 :
    m9sc_06bbaa_odBoxOk 2
      ⟨479, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_263 :
    m9sc_06bbaa_odBoxOk 2
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_264 :
    m9sc_06bbaa_odBoxOk 2
      ⟨487, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_265 :
    m9sc_06bbaa_odBoxOk 2
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_266 :
    m9sc_06bbaa_odBoxOk 2
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_267 :
    m9sc_06bbaa_odBoxOk 2
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_268 :
    m9sc_06bbaa_odBoxOk 2
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_269 :
    m9sc_06bbaa_odBoxOk 2
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_270 :
    m9sc_06bbaa_odBoxOk 2
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_271 :
    m9sc_06bbaa_odBoxOk 2
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_272 :
    m9sc_06bbaa_odBoxOk 2
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_273 :
    m9sc_06bbaa_odBoxOk 2
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_274 :
    m9sc_06bbaa_odBoxOk 2
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_275 :
    m9sc_06bbaa_odBoxOk 2
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_276 :
    m9sc_06bbaa_odBoxOk 2
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_277 :
    m9sc_06bbaa_odBoxOk 2
      ⟨539, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_278 :
    m9sc_06bbaa_odBoxOk 2
      ⟨543, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_279 :
    m9sc_06bbaa_odBoxOk 2
      ⟨551, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_280 :
    m9sc_06bbaa_odBoxOk 2
      ⟨559, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_281 :
    m9sc_06bbaa_odBoxOk 2
      ⟨567, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_282 :
    m9sc_06bbaa_odBoxOk 2
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_283 :
    m9sc_06bbaa_odBoxOk 2
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_284 :
    m9sc_06bbaa_odBoxOk 2
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_285 :
    m9sc_06bbaa_odBoxOk 2
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_286 :
    m9sc_06bbaa_odBoxOk 2
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_287 :
    m9sc_06bbaa_odBoxOk 2
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_288 :
    m9sc_06bbaa_odBoxOk 2
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_289 :
    m9sc_06bbaa_odBoxOk 2
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_290 :
    m9sc_06bbaa_odBoxOk 2
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_291 :
    m9sc_06bbaa_odBoxOk 2
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_292 :
    m9sc_06bbaa_odBoxOk 2
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_293 :
    m9sc_06bbaa_odBoxOk 2
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_294 :
    m9sc_06bbaa_odBoxOk 2
      ⟨671, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_295 :
    m9sc_06bbaa_odBoxOk 2
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_296 :
    m9sc_06bbaa_odBoxOk 2
      ⟨703, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_297 :
    m9sc_06bbaa_odBoxOk 2
      ⟨719, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_298 :
    m9sc_06bbaa_odBoxOk 2
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_299 :
    m9sc_06bbaa_odBoxOk 2
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_300 :
    m9sc_06bbaa_odBoxOk 2
      ⟨767, 783, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_301 :
    m9sc_06bbaa_odBoxOk 2
      ⟨783, 799, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_302 :
    m9sc_06bbaa_odBoxOk 2
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_303 :
    m9sc_06bbaa_odBoxOk 2
      ⟨815, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_304 :
    m9sc_06bbaa_odBoxOk 2
      ⟨831, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_305 :
    m9sc_06bbaa_odBoxOk 2
      ⟨847, 863, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_306 :
    m9sc_06bbaa_odBoxOk 2
      ⟨863, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_307 :
    m9sc_06bbaa_odBoxOk 2
      ⟨879, 895, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_308 :
    m9sc_06bbaa_odBoxOk 2
      ⟨895, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_309 :
    m9sc_06bbaa_odBoxOk 2
      ⟨911, 927, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_310 :
    m9sc_06bbaa_odBoxOk 2
      ⟨927, 959, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_311 :
    m9sc_06bbaa_odBoxOk 2
      ⟨959, 991, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_312 :
    m9sc_06bbaa_odBoxOk 2
      ⟨991, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_313 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1023, 1055, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_314 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1055, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_315 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_316 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_317 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_318 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_319 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_320 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_321 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_322 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1311, 1343, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_323 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1343, 1375, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_324 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1375, 1407, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_325 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1407, 1471, 64, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_326 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1471, 1535, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_327 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1535, 1599, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_328 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1599, 1663, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_329 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1663, 1727, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_330 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1727, 1791, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_331 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_332 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1855, 1919, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_333 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1919, 1983, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_334 :
    m9sc_06bbaa_odBoxOk 2
      ⟨1983, 2047, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_335 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2047, 2111, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_336 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2111, 2175, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_337 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2175, 2239, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_338 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2239, 2303, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_339 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2303, 2367, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_340 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2367, 2495, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_341 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2495, 2623, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_342 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2623, 2751, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_343 :
    m9sc_06bbaa_odBoxOk 2
      ⟨2751, 2879, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_344 :
    m9sc_06bbaa_odBoxOk 2
      ⟨5758, 5951, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_345 :
    m9sc_06bbaa_odBoxOk 2
      ⟨5951, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_06bbaa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      522 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      3 1 (m9sc_06bbaa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_59 <|
  hr
private theorem m9sc_06bbaa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      582 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      522 128 (m9sc_06bbaa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_119 <|
  hr
private theorem m9sc_06bbaa_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      335 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      582 128 (m9sc_06bbaa_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_179 <|
  hr
private theorem m9sc_06bbaa_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      433 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      335 64 (m9sc_06bbaa_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_239 <|
  hr
private theorem m9sc_06bbaa_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      767 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      433 64 (m9sc_06bbaa_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_299 <|
  hr
private theorem m9sc_06bbaa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      767 64 m9sc_06bbaa_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_06bbaa_od2_345 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_06bbaa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_06bbaa_pPos m9sc_06bbaa_pNeg m9sc_06bbaa_pPosCol m9sc_06bbaa_pNegCol
      4134 4135 11016 11018 8000 2
      48 1
      3 1 m9sc_06bbaa_od2_boxes = true :=
  m9sc_06bbaa_od2_ok_s0 <|
  m9sc_06bbaa_od2_ok_s1 <|
  m9sc_06bbaa_od2_ok_s2 <|
  m9sc_06bbaa_od2_ok_s3 <|
  m9sc_06bbaa_od2_ok_s4 <|
  m9sc_06bbaa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
