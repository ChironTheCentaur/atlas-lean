/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9ABA4U00bCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.3735,1.374062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aba4u_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba4u_00b_od2_0 :
    m9aba4u_00b_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_1 :
    m9aba4u_00b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_2 :
    m9aba4u_00b_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_3 :
    m9aba4u_00b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_4 :
    m9aba4u_00b_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_5 :
    m9aba4u_00b_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_6 :
    m9aba4u_00b_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_7 :
    m9aba4u_00b_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_8 :
    m9aba4u_00b_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_9 :
    m9aba4u_00b_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_10 :
    m9aba4u_00b_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_11 :
    m9aba4u_00b_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_12 :
    m9aba4u_00b_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_13 :
    m9aba4u_00b_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_14 :
    m9aba4u_00b_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_15 :
    m9aba4u_00b_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_16 :
    m9aba4u_00b_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_17 :
    m9aba4u_00b_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_18 :
    m9aba4u_00b_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_19 :
    m9aba4u_00b_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_20 :
    m9aba4u_00b_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_21 :
    m9aba4u_00b_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_22 :
    m9aba4u_00b_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_23 :
    m9aba4u_00b_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_24 :
    m9aba4u_00b_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_25 :
    m9aba4u_00b_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_26 :
    m9aba4u_00b_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_27 :
    m9aba4u_00b_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_28 :
    m9aba4u_00b_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_29 :
    m9aba4u_00b_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_30 :
    m9aba4u_00b_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_31 :
    m9aba4u_00b_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_32 :
    m9aba4u_00b_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_33 :
    m9aba4u_00b_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_34 :
    m9aba4u_00b_odBoxOk 2
      ⟨499, 500, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_35 :
    m9aba4u_00b_odBoxOk 2
      ⟨500, 501, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_36 :
    m9aba4u_00b_odBoxOk 2
      ⟨501, 502, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_37 :
    m9aba4u_00b_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_38 :
    m9aba4u_00b_odBoxOk 2
      ⟨503, 504, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_39 :
    m9aba4u_00b_odBoxOk 2
      ⟨504, 505, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_40 :
    m9aba4u_00b_odBoxOk 2
      ⟨505, 506, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_41 :
    m9aba4u_00b_odBoxOk 2
      ⟨506, 507, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_42 :
    m9aba4u_00b_odBoxOk 2
      ⟨507, 508, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_43 :
    m9aba4u_00b_odBoxOk 2
      ⟨508, 509, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_44 :
    m9aba4u_00b_odBoxOk 2
      ⟨509, 510, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_45 :
    m9aba4u_00b_odBoxOk 2
      ⟨510, 511, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_46 :
    m9aba4u_00b_odBoxOk 2
      ⟨511, 512, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_47 :
    m9aba4u_00b_odBoxOk 2
      ⟨512, 513, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_48 :
    m9aba4u_00b_odBoxOk 2
      ⟨513, 514, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_49 :
    m9aba4u_00b_odBoxOk 2
      ⟨514, 515, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_50 :
    m9aba4u_00b_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_51 :
    m9aba4u_00b_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_52 :
    m9aba4u_00b_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_53 :
    m9aba4u_00b_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_54 :
    m9aba4u_00b_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_55 :
    m9aba4u_00b_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_56 :
    m9aba4u_00b_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_57 :
    m9aba4u_00b_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_58 :
    m9aba4u_00b_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_59 :
    m9aba4u_00b_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_60 :
    m9aba4u_00b_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_61 :
    m9aba4u_00b_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_62 :
    m9aba4u_00b_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_63 :
    m9aba4u_00b_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_64 :
    m9aba4u_00b_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_65 :
    m9aba4u_00b_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_66 :
    m9aba4u_00b_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_67 :
    m9aba4u_00b_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_68 :
    m9aba4u_00b_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_69 :
    m9aba4u_00b_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_70 :
    m9aba4u_00b_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_71 :
    m9aba4u_00b_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_72 :
    m9aba4u_00b_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_73 :
    m9aba4u_00b_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_74 :
    m9aba4u_00b_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_75 :
    m9aba4u_00b_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_76 :
    m9aba4u_00b_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_77 :
    m9aba4u_00b_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_78 :
    m9aba4u_00b_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_79 :
    m9aba4u_00b_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_80 :
    m9aba4u_00b_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_81 :
    m9aba4u_00b_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_82 :
    m9aba4u_00b_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_83 :
    m9aba4u_00b_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_84 :
    m9aba4u_00b_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_85 :
    m9aba4u_00b_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_86 :
    m9aba4u_00b_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_87 :
    m9aba4u_00b_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_88 :
    m9aba4u_00b_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_89 :
    m9aba4u_00b_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_90 :
    m9aba4u_00b_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_91 :
    m9aba4u_00b_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_92 :
    m9aba4u_00b_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_93 :
    m9aba4u_00b_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_94 :
    m9aba4u_00b_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_95 :
    m9aba4u_00b_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_96 :
    m9aba4u_00b_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_97 :
    m9aba4u_00b_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_98 :
    m9aba4u_00b_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_99 :
    m9aba4u_00b_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_100 :
    m9aba4u_00b_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_101 :
    m9aba4u_00b_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_102 :
    m9aba4u_00b_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_103 :
    m9aba4u_00b_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_104 :
    m9aba4u_00b_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_105 :
    m9aba4u_00b_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_106 :
    m9aba4u_00b_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_107 :
    m9aba4u_00b_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_108 :
    m9aba4u_00b_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_109 :
    m9aba4u_00b_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_110 :
    m9aba4u_00b_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_111 :
    m9aba4u_00b_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_112 :
    m9aba4u_00b_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_113 :
    m9aba4u_00b_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_114 :
    m9aba4u_00b_odBoxOk 2
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_115 :
    m9aba4u_00b_odBoxOk 2
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_116 :
    m9aba4u_00b_odBoxOk 2
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_117 :
    m9aba4u_00b_odBoxOk 2
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_118 :
    m9aba4u_00b_odBoxOk 2
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_119 :
    m9aba4u_00b_odBoxOk 2
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_120 :
    m9aba4u_00b_odBoxOk 2
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_121 :
    m9aba4u_00b_odBoxOk 2
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_122 :
    m9aba4u_00b_odBoxOk 2
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_123 :
    m9aba4u_00b_odBoxOk 2
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_124 :
    m9aba4u_00b_odBoxOk 2
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_125 :
    m9aba4u_00b_odBoxOk 2
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_126 :
    m9aba4u_00b_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_127 :
    m9aba4u_00b_odBoxOk 2
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_128 :
    m9aba4u_00b_odBoxOk 2
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_129 :
    m9aba4u_00b_odBoxOk 2
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_130 :
    m9aba4u_00b_odBoxOk 2
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_131 :
    m9aba4u_00b_odBoxOk 2
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_132 :
    m9aba4u_00b_odBoxOk 2
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_133 :
    m9aba4u_00b_odBoxOk 2
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_134 :
    m9aba4u_00b_odBoxOk 2
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_135 :
    m9aba4u_00b_odBoxOk 2
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_136 :
    m9aba4u_00b_odBoxOk 2
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_137 :
    m9aba4u_00b_odBoxOk 2
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_138 :
    m9aba4u_00b_odBoxOk 2
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_139 :
    m9aba4u_00b_odBoxOk 2
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_140 :
    m9aba4u_00b_odBoxOk 2
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_141 :
    m9aba4u_00b_odBoxOk 2
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_142 :
    m9aba4u_00b_odBoxOk 2
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_143 :
    m9aba4u_00b_odBoxOk 2
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_144 :
    m9aba4u_00b_odBoxOk 2
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_145 :
    m9aba4u_00b_odBoxOk 2
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_146 :
    m9aba4u_00b_odBoxOk 2
      ⟨611, 613, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_147 :
    m9aba4u_00b_odBoxOk 2
      ⟨613, 615, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_148 :
    m9aba4u_00b_odBoxOk 2
      ⟨615, 617, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_149 :
    m9aba4u_00b_odBoxOk 2
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_150 :
    m9aba4u_00b_odBoxOk 2
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_151 :
    m9aba4u_00b_odBoxOk 2
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_152 :
    m9aba4u_00b_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_153 :
    m9aba4u_00b_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_154 :
    m9aba4u_00b_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_155 :
    m9aba4u_00b_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_156 :
    m9aba4u_00b_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_157 :
    m9aba4u_00b_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_158 :
    m9aba4u_00b_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_159 :
    m9aba4u_00b_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_160 :
    m9aba4u_00b_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_161 :
    m9aba4u_00b_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_162 :
    m9aba4u_00b_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_163 :
    m9aba4u_00b_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_164 :
    m9aba4u_00b_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_165 :
    m9aba4u_00b_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_166 :
    m9aba4u_00b_odBoxOk 2
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_167 :
    m9aba4u_00b_odBoxOk 2
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_168 :
    m9aba4u_00b_odBoxOk 2
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_169 :
    m9aba4u_00b_odBoxOk 2
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_170 :
    m9aba4u_00b_odBoxOk 2
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_171 :
    m9aba4u_00b_odBoxOk 2
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_172 :
    m9aba4u_00b_odBoxOk 2
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_173 :
    m9aba4u_00b_odBoxOk 2
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_174 :
    m9aba4u_00b_odBoxOk 2
      ⟨667, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_175 :
    m9aba4u_00b_odBoxOk 2
      ⟨669, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_176 :
    m9aba4u_00b_odBoxOk 2
      ⟨671, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_177 :
    m9aba4u_00b_odBoxOk 2
      ⟨673, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_178 :
    m9aba4u_00b_odBoxOk 2
      ⟨675, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_179 :
    m9aba4u_00b_odBoxOk 2
      ⟨677, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_180 :
    m9aba4u_00b_odBoxOk 2
      ⟨679, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_181 :
    m9aba4u_00b_odBoxOk 2
      ⟨681, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_182 :
    m9aba4u_00b_odBoxOk 2
      ⟨683, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_183 :
    m9aba4u_00b_odBoxOk 2
      ⟨685, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_184 :
    m9aba4u_00b_odBoxOk 2
      ⟨687, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_185 :
    m9aba4u_00b_odBoxOk 2
      ⟨691, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_186 :
    m9aba4u_00b_odBoxOk 2
      ⟨695, 699, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_187 :
    m9aba4u_00b_odBoxOk 2
      ⟨699, 703, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_188 :
    m9aba4u_00b_odBoxOk 2
      ⟨703, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_189 :
    m9aba4u_00b_odBoxOk 2
      ⟨707, 711, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_190 :
    m9aba4u_00b_odBoxOk 2
      ⟨711, 715, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_191 :
    m9aba4u_00b_odBoxOk 2
      ⟨715, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_192 :
    m9aba4u_00b_odBoxOk 2
      ⟨719, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_193 :
    m9aba4u_00b_odBoxOk 2
      ⟨723, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_194 :
    m9aba4u_00b_odBoxOk 2
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_195 :
    m9aba4u_00b_odBoxOk 2
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_196 :
    m9aba4u_00b_odBoxOk 2
      ⟨735, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_197 :
    m9aba4u_00b_odBoxOk 2
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_198 :
    m9aba4u_00b_odBoxOk 2
      ⟨743, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_199 :
    m9aba4u_00b_odBoxOk 2
      ⟨747, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_200 :
    m9aba4u_00b_odBoxOk 2
      ⟨751, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_201 :
    m9aba4u_00b_odBoxOk 2
      ⟨755, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_202 :
    m9aba4u_00b_odBoxOk 2
      ⟨759, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_203 :
    m9aba4u_00b_odBoxOk 2
      ⟨763, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_204 :
    m9aba4u_00b_odBoxOk 2
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_205 :
    m9aba4u_00b_odBoxOk 2
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_206 :
    m9aba4u_00b_odBoxOk 2
      ⟨775, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_207 :
    m9aba4u_00b_odBoxOk 2
      ⟨779, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_208 :
    m9aba4u_00b_odBoxOk 2
      ⟨783, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_209 :
    m9aba4u_00b_odBoxOk 2
      ⟨787, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_210 :
    m9aba4u_00b_odBoxOk 2
      ⟨791, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_211 :
    m9aba4u_00b_odBoxOk 2
      ⟨795, 799, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_212 :
    m9aba4u_00b_odBoxOk 2
      ⟨799, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_213 :
    m9aba4u_00b_odBoxOk 2
      ⟨803, 807, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_214 :
    m9aba4u_00b_odBoxOk 2
      ⟨807, 811, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_215 :
    m9aba4u_00b_odBoxOk 2
      ⟨811, 815, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_216 :
    m9aba4u_00b_odBoxOk 2
      ⟨815, 819, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_217 :
    m9aba4u_00b_odBoxOk 2
      ⟨819, 823, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_218 :
    m9aba4u_00b_odBoxOk 2
      ⟨823, 827, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_219 :
    m9aba4u_00b_odBoxOk 2
      ⟨827, 831, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_220 :
    m9aba4u_00b_odBoxOk 2
      ⟨831, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_221 :
    m9aba4u_00b_odBoxOk 2
      ⟨835, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_222 :
    m9aba4u_00b_odBoxOk 2
      ⟨839, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_223 :
    m9aba4u_00b_odBoxOk 2
      ⟨843, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_224 :
    m9aba4u_00b_odBoxOk 2
      ⟨847, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_225 :
    m9aba4u_00b_odBoxOk 2
      ⟨851, 855, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_226 :
    m9aba4u_00b_odBoxOk 2
      ⟨855, 859, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_227 :
    m9aba4u_00b_odBoxOk 2
      ⟨859, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_228 :
    m9aba4u_00b_odBoxOk 2
      ⟨863, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_229 :
    m9aba4u_00b_odBoxOk 2
      ⟨867, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_230 :
    m9aba4u_00b_odBoxOk 2
      ⟨871, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_231 :
    m9aba4u_00b_odBoxOk 2
      ⟨875, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_232 :
    m9aba4u_00b_odBoxOk 2
      ⟨879, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_233 :
    m9aba4u_00b_odBoxOk 2
      ⟨883, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_234 :
    m9aba4u_00b_odBoxOk 2
      ⟨887, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_235 :
    m9aba4u_00b_odBoxOk 2
      ⟨891, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_236 :
    m9aba4u_00b_odBoxOk 2
      ⟨895, 899, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_237 :
    m9aba4u_00b_odBoxOk 2
      ⟨899, 903, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_238 :
    m9aba4u_00b_odBoxOk 2
      ⟨903, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_239 :
    m9aba4u_00b_odBoxOk 2
      ⟨907, 911, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_240 :
    m9aba4u_00b_odBoxOk 2
      ⟨911, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_241 :
    m9aba4u_00b_odBoxOk 2
      ⟨915, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_242 :
    m9aba4u_00b_odBoxOk 2
      ⟨919, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_243 :
    m9aba4u_00b_odBoxOk 2
      ⟨923, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_244 :
    m9aba4u_00b_odBoxOk 2
      ⟨927, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_245 :
    m9aba4u_00b_odBoxOk 2
      ⟨931, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_246 :
    m9aba4u_00b_odBoxOk 2
      ⟨935, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_247 :
    m9aba4u_00b_odBoxOk 2
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_248 :
    m9aba4u_00b_odBoxOk 2
      ⟨943, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_249 :
    m9aba4u_00b_odBoxOk 2
      ⟨947, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_250 :
    m9aba4u_00b_odBoxOk 2
      ⟨951, 959, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_251 :
    m9aba4u_00b_odBoxOk 2
      ⟨959, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_252 :
    m9aba4u_00b_odBoxOk 2
      ⟨967, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_253 :
    m9aba4u_00b_odBoxOk 2
      ⟨975, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_254 :
    m9aba4u_00b_odBoxOk 2
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_255 :
    m9aba4u_00b_odBoxOk 2
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_256 :
    m9aba4u_00b_odBoxOk 2
      ⟨999, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_257 :
    m9aba4u_00b_odBoxOk 2
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_258 :
    m9aba4u_00b_odBoxOk 2
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_259 :
    m9aba4u_00b_odBoxOk 2
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_260 :
    m9aba4u_00b_odBoxOk 2
      ⟨1031, 1039, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_261 :
    m9aba4u_00b_odBoxOk 2
      ⟨1039, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_262 :
    m9aba4u_00b_odBoxOk 2
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_263 :
    m9aba4u_00b_odBoxOk 2
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_264 :
    m9aba4u_00b_odBoxOk 2
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_265 :
    m9aba4u_00b_odBoxOk 2
      ⟨1071, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_266 :
    m9aba4u_00b_odBoxOk 2
      ⟨1079, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_267 :
    m9aba4u_00b_odBoxOk 2
      ⟨1087, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_268 :
    m9aba4u_00b_odBoxOk 2
      ⟨1095, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_269 :
    m9aba4u_00b_odBoxOk 2
      ⟨1111, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_270 :
    m9aba4u_00b_odBoxOk 2
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_271 :
    m9aba4u_00b_odBoxOk 2
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_272 :
    m9aba4u_00b_odBoxOk 2
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_273 :
    m9aba4u_00b_odBoxOk 2
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_274 :
    m9aba4u_00b_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_275 :
    m9aba4u_00b_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_276 :
    m9aba4u_00b_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_277 :
    m9aba4u_00b_odBoxOk 2
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_278 :
    m9aba4u_00b_odBoxOk 2
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_279 :
    m9aba4u_00b_odBoxOk 2
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_280 :
    m9aba4u_00b_odBoxOk 2
      ⟨1287, 1303, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_281 :
    m9aba4u_00b_odBoxOk 2
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_282 :
    m9aba4u_00b_odBoxOk 2
      ⟨1319, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_283 :
    m9aba4u_00b_odBoxOk 2
      ⟨1335, 1351, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_284 :
    m9aba4u_00b_odBoxOk 2
      ⟨1351, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_285 :
    m9aba4u_00b_odBoxOk 2
      ⟨1367, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_286 :
    m9aba4u_00b_odBoxOk 2
      ⟨1383, 1415, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_287 :
    m9aba4u_00b_odBoxOk 2
      ⟨1415, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_288 :
    m9aba4u_00b_odBoxOk 2
      ⟨1447, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_289 :
    m9aba4u_00b_odBoxOk 2
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_290 :
    m9aba4u_00b_odBoxOk 2
      ⟨1511, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_291 :
    m9aba4u_00b_odBoxOk 2
      ⟨1543, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_292 :
    m9aba4u_00b_odBoxOk 2
      ⟨1575, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_293 :
    m9aba4u_00b_odBoxOk 2
      ⟨1607, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_294 :
    m9aba4u_00b_odBoxOk 2
      ⟨1639, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_295 :
    m9aba4u_00b_odBoxOk 2
      ⟨1671, 1703, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_296 :
    m9aba4u_00b_odBoxOk 2
      ⟨1703, 1735, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_297 :
    m9aba4u_00b_odBoxOk 2
      ⟨1735, 1767, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_298 :
    m9aba4u_00b_odBoxOk 2
      ⟨1767, 1799, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_299 :
    m9aba4u_00b_odBoxOk 2
      ⟨1799, 1831, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_300 :
    m9aba4u_00b_odBoxOk 2
      ⟨1831, 1863, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_301 :
    m9aba4u_00b_odBoxOk 2
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_302 :
    m9aba4u_00b_odBoxOk 2
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_303 :
    m9aba4u_00b_odBoxOk 2
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_304 :
    m9aba4u_00b_odBoxOk 2
      ⟨1959, 2023, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_305 :
    m9aba4u_00b_odBoxOk 2
      ⟨2023, 2087, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_306 :
    m9aba4u_00b_odBoxOk 2
      ⟨2087, 2151, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_307 :
    m9aba4u_00b_odBoxOk 2
      ⟨2151, 2215, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_308 :
    m9aba4u_00b_odBoxOk 2
      ⟨2215, 2279, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_309 :
    m9aba4u_00b_odBoxOk 2
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_310 :
    m9aba4u_00b_odBoxOk 2
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_311 :
    m9aba4u_00b_odBoxOk 2
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_312 :
    m9aba4u_00b_odBoxOk 2
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_313 :
    m9aba4u_00b_odBoxOk 2
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_314 :
    m9aba4u_00b_odBoxOk 2
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_315 :
    m9aba4u_00b_odBoxOk 2
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_316 :
    m9aba4u_00b_odBoxOk 2
      ⟨2727, 2791, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_317 :
    m9aba4u_00b_odBoxOk 2
      ⟨2791, 2855, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_318 :
    m9aba4u_00b_odBoxOk 2
      ⟨2855, 2919, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_319 :
    m9aba4u_00b_odBoxOk 2
      ⟨2919, 2983, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_320 :
    m9aba4u_00b_odBoxOk 2
      ⟨2983, 3047, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_321 :
    m9aba4u_00b_odBoxOk 2
      ⟨3047, 3111, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_322 :
    m9aba4u_00b_odBoxOk 2
      ⟨3111, 3239, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_323 :
    m9aba4u_00b_odBoxOk 2
      ⟨3239, 3367, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_324 :
    m9aba4u_00b_odBoxOk 2
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_325 :
    m9aba4u_00b_odBoxOk 2
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_326 :
    m9aba4u_00b_odBoxOk 2
      ⟨3623, 3751, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_327 :
    m9aba4u_00b_odBoxOk 2
      ⟨3751, 3879, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_328 :
    m9aba4u_00b_odBoxOk 2
      ⟨3879, 4007, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_329 :
    m9aba4u_00b_odBoxOk 2
      ⟨4007, 4135, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_330 :
    m9aba4u_00b_odBoxOk 2
      ⟨4135, 4263, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_331 :
    m9aba4u_00b_odBoxOk 2
      ⟨4263, 4391, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_332 :
    m9aba4u_00b_odBoxOk 2
      ⟨4391, 4519, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_333 :
    m9aba4u_00b_odBoxOk 2
      ⟨4519, 4647, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_334 :
    m9aba4u_00b_odBoxOk 2
      ⟨4647, 4775, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_335 :
    m9aba4u_00b_odBoxOk 2
      ⟨4775, 4903, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_336 :
    m9aba4u_00b_odBoxOk 2
      ⟨4903, 5031, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_337 :
    m9aba4u_00b_odBoxOk 2
      ⟨5031, 5159, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_338 :
    m9aba4u_00b_odBoxOk 2
      ⟨5159, 5287, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_339 :
    m9aba4u_00b_odBoxOk 2
      ⟨5287, 5543, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_340 :
    m9aba4u_00b_odBoxOk 2
      ⟨5543, 5799, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_341 :
    m9aba4u_00b_odBoxOk 2
      ⟨11598, 11943, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_342 :
    m9aba4u_00b_odBoxOk 2
      ⟨11943, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      525 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      3 1 (m9aba4u_00b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_59 <|
  hr
private theorem m9aba4u_00b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      585 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      525 128 (m9aba4u_00b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_119 <|
  hr
private theorem m9aba4u_00b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      679 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      585 128 (m9aba4u_00b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_179 <|
  hr
private theorem m9aba4u_00b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      911 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      679 128 (m9aba4u_00b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_239 <|
  hr
private theorem m9aba4u_00b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      1831 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      911 128 (m9aba4u_00b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_299 <|
  hr
private theorem m9aba4u_00b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      1831 128 m9aba4u_00b_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00b_od2_342 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba4u_00b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00b_pPos m9aba4u_00b_pNeg m9aba4u_00b_pPosCol m9aba4u_00b_pNegCol
      8264 8272 21976 21985 16000 2
      48 1
      3 1 m9aba4u_00b_od2_boxes = true :=
  m9aba4u_00b_od2_ok_s0 <|
  m9aba4u_00b_od2_ok_s1 <|
  m9aba4u_00b_od2_ok_s2 <|
  m9aba4u_00b_od2_ok_s3 <|
  m9aba4u_00b_od2_ok_s4 <|
  m9aba4u_00b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
