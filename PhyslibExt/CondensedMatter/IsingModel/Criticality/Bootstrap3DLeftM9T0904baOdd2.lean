/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.51675]x[1.4,1.4005]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t09_04ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04ba_od2_0 :
    m9t09_04ba_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_1 :
    m9t09_04ba_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_2 :
    m9t09_04ba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_3 :
    m9t09_04ba_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_4 :
    m9t09_04ba_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_5 :
    m9t09_04ba_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_6 :
    m9t09_04ba_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_7 :
    m9t09_04ba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_8 :
    m9t09_04ba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_9 :
    m9t09_04ba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_10 :
    m9t09_04ba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_11 :
    m9t09_04ba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_12 :
    m9t09_04ba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_13 :
    m9t09_04ba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_14 :
    m9t09_04ba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_15 :
    m9t09_04ba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_16 :
    m9t09_04ba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_17 :
    m9t09_04ba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_18 :
    m9t09_04ba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_19 :
    m9t09_04ba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_20 :
    m9t09_04ba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_21 :
    m9t09_04ba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_22 :
    m9t09_04ba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_23 :
    m9t09_04ba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_24 :
    m9t09_04ba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_25 :
    m9t09_04ba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_26 :
    m9t09_04ba_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_27 :
    m9t09_04ba_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_28 :
    m9t09_04ba_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_29 :
    m9t09_04ba_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_30 :
    m9t09_04ba_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_31 :
    m9t09_04ba_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_32 :
    m9t09_04ba_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_33 :
    m9t09_04ba_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_34 :
    m9t09_04ba_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_35 :
    m9t09_04ba_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_36 :
    m9t09_04ba_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_37 :
    m9t09_04ba_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_38 :
    m9t09_04ba_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_39 :
    m9t09_04ba_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_40 :
    m9t09_04ba_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_41 :
    m9t09_04ba_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_42 :
    m9t09_04ba_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_43 :
    m9t09_04ba_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_44 :
    m9t09_04ba_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_45 :
    m9t09_04ba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_46 :
    m9t09_04ba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_47 :
    m9t09_04ba_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_48 :
    m9t09_04ba_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_49 :
    m9t09_04ba_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_50 :
    m9t09_04ba_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_51 :
    m9t09_04ba_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_52 :
    m9t09_04ba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_53 :
    m9t09_04ba_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_54 :
    m9t09_04ba_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_55 :
    m9t09_04ba_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_56 :
    m9t09_04ba_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_57 :
    m9t09_04ba_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_58 :
    m9t09_04ba_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_59 :
    m9t09_04ba_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_60 :
    m9t09_04ba_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_61 :
    m9t09_04ba_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_62 :
    m9t09_04ba_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_63 :
    m9t09_04ba_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_64 :
    m9t09_04ba_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_65 :
    m9t09_04ba_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_66 :
    m9t09_04ba_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_67 :
    m9t09_04ba_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_68 :
    m9t09_04ba_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_69 :
    m9t09_04ba_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_70 :
    m9t09_04ba_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_71 :
    m9t09_04ba_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_72 :
    m9t09_04ba_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_73 :
    m9t09_04ba_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_74 :
    m9t09_04ba_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_75 :
    m9t09_04ba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_76 :
    m9t09_04ba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_77 :
    m9t09_04ba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_78 :
    m9t09_04ba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_79 :
    m9t09_04ba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_80 :
    m9t09_04ba_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_81 :
    m9t09_04ba_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_82 :
    m9t09_04ba_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_83 :
    m9t09_04ba_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_84 :
    m9t09_04ba_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_85 :
    m9t09_04ba_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_86 :
    m9t09_04ba_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_87 :
    m9t09_04ba_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_88 :
    m9t09_04ba_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_89 :
    m9t09_04ba_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_90 :
    m9t09_04ba_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_91 :
    m9t09_04ba_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_92 :
    m9t09_04ba_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_93 :
    m9t09_04ba_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_94 :
    m9t09_04ba_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_95 :
    m9t09_04ba_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_96 :
    m9t09_04ba_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_97 :
    m9t09_04ba_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_98 :
    m9t09_04ba_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_99 :
    m9t09_04ba_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_100 :
    m9t09_04ba_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_101 :
    m9t09_04ba_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_102 :
    m9t09_04ba_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_103 :
    m9t09_04ba_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_104 :
    m9t09_04ba_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_105 :
    m9t09_04ba_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_106 :
    m9t09_04ba_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_107 :
    m9t09_04ba_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_108 :
    m9t09_04ba_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_109 :
    m9t09_04ba_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_110 :
    m9t09_04ba_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_111 :
    m9t09_04ba_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_112 :
    m9t09_04ba_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_113 :
    m9t09_04ba_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_114 :
    m9t09_04ba_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_115 :
    m9t09_04ba_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_116 :
    m9t09_04ba_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_117 :
    m9t09_04ba_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_118 :
    m9t09_04ba_odBoxOk 2
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_119 :
    m9t09_04ba_odBoxOk 2
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_120 :
    m9t09_04ba_odBoxOk 2
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_121 :
    m9t09_04ba_odBoxOk 2
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_122 :
    m9t09_04ba_odBoxOk 2
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_123 :
    m9t09_04ba_odBoxOk 2
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_124 :
    m9t09_04ba_odBoxOk 2
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_125 :
    m9t09_04ba_odBoxOk 2
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_126 :
    m9t09_04ba_odBoxOk 2
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_127 :
    m9t09_04ba_odBoxOk 2
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_128 :
    m9t09_04ba_odBoxOk 2
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_129 :
    m9t09_04ba_odBoxOk 2
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_130 :
    m9t09_04ba_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_131 :
    m9t09_04ba_odBoxOk 2
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_132 :
    m9t09_04ba_odBoxOk 2
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_133 :
    m9t09_04ba_odBoxOk 2
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_134 :
    m9t09_04ba_odBoxOk 2
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_135 :
    m9t09_04ba_odBoxOk 2
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_136 :
    m9t09_04ba_odBoxOk 2
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_137 :
    m9t09_04ba_odBoxOk 2
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_138 :
    m9t09_04ba_odBoxOk 2
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_139 :
    m9t09_04ba_odBoxOk 2
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_140 :
    m9t09_04ba_odBoxOk 2
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_141 :
    m9t09_04ba_odBoxOk 2
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_142 :
    m9t09_04ba_odBoxOk 2
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_143 :
    m9t09_04ba_odBoxOk 2
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_144 :
    m9t09_04ba_odBoxOk 2
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_145 :
    m9t09_04ba_odBoxOk 2
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_146 :
    m9t09_04ba_odBoxOk 2
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_147 :
    m9t09_04ba_odBoxOk 2
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_148 :
    m9t09_04ba_odBoxOk 2
      ⟨609, 610, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_149 :
    m9t09_04ba_odBoxOk 2
      ⟨610, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_150 :
    m9t09_04ba_odBoxOk 2
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_151 :
    m9t09_04ba_odBoxOk 2
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_152 :
    m9t09_04ba_odBoxOk 2
      ⟨613, 614, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_153 :
    m9t09_04ba_odBoxOk 2
      ⟨614, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_154 :
    m9t09_04ba_odBoxOk 2
      ⟨615, 616, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_155 :
    m9t09_04ba_odBoxOk 2
      ⟨616, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_156 :
    m9t09_04ba_odBoxOk 2
      ⟨617, 618, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_157 :
    m9t09_04ba_odBoxOk 2
      ⟨618, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_158 :
    m9t09_04ba_odBoxOk 2
      ⟨619, 620, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_159 :
    m9t09_04ba_odBoxOk 2
      ⟨620, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_160 :
    m9t09_04ba_odBoxOk 2
      ⟨621, 622, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_161 :
    m9t09_04ba_odBoxOk 2
      ⟨622, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_162 :
    m9t09_04ba_odBoxOk 2
      ⟨623, 624, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_163 :
    m9t09_04ba_odBoxOk 2
      ⟨312, 313, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_164 :
    m9t09_04ba_odBoxOk 2
      ⟨313, 314, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_165 :
    m9t09_04ba_odBoxOk 2
      ⟨314, 315, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_166 :
    m9t09_04ba_odBoxOk 2
      ⟨315, 316, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_167 :
    m9t09_04ba_odBoxOk 2
      ⟨316, 317, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_168 :
    m9t09_04ba_odBoxOk 2
      ⟨317, 318, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_169 :
    m9t09_04ba_odBoxOk 2
      ⟨318, 319, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_170 :
    m9t09_04ba_odBoxOk 2
      ⟨319, 320, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_171 :
    m9t09_04ba_odBoxOk 2
      ⟨320, 321, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_172 :
    m9t09_04ba_odBoxOk 2
      ⟨321, 322, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_173 :
    m9t09_04ba_odBoxOk 2
      ⟨322, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_174 :
    m9t09_04ba_odBoxOk 2
      ⟨323, 324, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_175 :
    m9t09_04ba_odBoxOk 2
      ⟨324, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_176 :
    m9t09_04ba_odBoxOk 2
      ⟨325, 326, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_177 :
    m9t09_04ba_odBoxOk 2
      ⟨326, 327, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_178 :
    m9t09_04ba_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_179 :
    m9t09_04ba_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_180 :
    m9t09_04ba_odBoxOk 2
      ⟨329, 330, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_181 :
    m9t09_04ba_odBoxOk 2
      ⟨330, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_182 :
    m9t09_04ba_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_183 :
    m9t09_04ba_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_184 :
    m9t09_04ba_odBoxOk 2
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_185 :
    m9t09_04ba_odBoxOk 2
      ⟨334, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_186 :
    m9t09_04ba_odBoxOk 2
      ⟨335, 336, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_187 :
    m9t09_04ba_odBoxOk 2
      ⟨336, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_188 :
    m9t09_04ba_odBoxOk 2
      ⟨337, 338, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_189 :
    m9t09_04ba_odBoxOk 2
      ⟨338, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_190 :
    m9t09_04ba_odBoxOk 2
      ⟨339, 340, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_191 :
    m9t09_04ba_odBoxOk 2
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_192 :
    m9t09_04ba_odBoxOk 2
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_193 :
    m9t09_04ba_odBoxOk 2
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_194 :
    m9t09_04ba_odBoxOk 2
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_195 :
    m9t09_04ba_odBoxOk 2
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_196 :
    m9t09_04ba_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_197 :
    m9t09_04ba_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_198 :
    m9t09_04ba_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_199 :
    m9t09_04ba_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_200 :
    m9t09_04ba_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_201 :
    m9t09_04ba_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_202 :
    m9t09_04ba_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_203 :
    m9t09_04ba_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_204 :
    m9t09_04ba_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_205 :
    m9t09_04ba_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_206 :
    m9t09_04ba_odBoxOk 2
      ⟨355, 356, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_207 :
    m9t09_04ba_odBoxOk 2
      ⟨356, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_208 :
    m9t09_04ba_odBoxOk 2
      ⟨357, 358, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_209 :
    m9t09_04ba_odBoxOk 2
      ⟨358, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_210 :
    m9t09_04ba_odBoxOk 2
      ⟨359, 360, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_211 :
    m9t09_04ba_odBoxOk 2
      ⟨360, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_212 :
    m9t09_04ba_odBoxOk 2
      ⟨361, 362, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_213 :
    m9t09_04ba_odBoxOk 2
      ⟨362, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_214 :
    m9t09_04ba_odBoxOk 2
      ⟨363, 364, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_215 :
    m9t09_04ba_odBoxOk 2
      ⟨182, 183, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_216 :
    m9t09_04ba_odBoxOk 2
      ⟨183, 184, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_217 :
    m9t09_04ba_odBoxOk 2
      ⟨184, 185, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_218 :
    m9t09_04ba_odBoxOk 2
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_219 :
    m9t09_04ba_odBoxOk 2
      ⟨186, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_220 :
    m9t09_04ba_odBoxOk 2
      ⟨187, 188, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_221 :
    m9t09_04ba_odBoxOk 2
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_222 :
    m9t09_04ba_odBoxOk 2
      ⟨189, 190, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_223 :
    m9t09_04ba_odBoxOk 2
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_224 :
    m9t09_04ba_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_225 :
    m9t09_04ba_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_226 :
    m9t09_04ba_odBoxOk 2
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_227 :
    m9t09_04ba_odBoxOk 2
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_228 :
    m9t09_04ba_odBoxOk 2
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_229 :
    m9t09_04ba_odBoxOk 2
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_230 :
    m9t09_04ba_odBoxOk 2
      ⟨197, 198, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_231 :
    m9t09_04ba_odBoxOk 2
      ⟨198, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_232 :
    m9t09_04ba_odBoxOk 2
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_233 :
    m9t09_04ba_odBoxOk 2
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_234 :
    m9t09_04ba_odBoxOk 2
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_235 :
    m9t09_04ba_odBoxOk 2
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_236 :
    m9t09_04ba_odBoxOk 2
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_237 :
    m9t09_04ba_odBoxOk 2
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_238 :
    m9t09_04ba_odBoxOk 2
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_239 :
    m9t09_04ba_odBoxOk 2
      ⟨206, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_240 :
    m9t09_04ba_odBoxOk 2
      ⟨207, 208, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_241 :
    m9t09_04ba_odBoxOk 2
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_242 :
    m9t09_04ba_odBoxOk 2
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_243 :
    m9t09_04ba_odBoxOk 2
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_244 :
    m9t09_04ba_odBoxOk 2
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_245 :
    m9t09_04ba_odBoxOk 2
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_246 :
    m9t09_04ba_odBoxOk 2
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_247 :
    m9t09_04ba_odBoxOk 2
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_248 :
    m9t09_04ba_odBoxOk 2
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_249 :
    m9t09_04ba_odBoxOk 2
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_250 :
    m9t09_04ba_odBoxOk 2
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_251 :
    m9t09_04ba_odBoxOk 2
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_252 :
    m9t09_04ba_odBoxOk 2
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_253 :
    m9t09_04ba_odBoxOk 2
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_254 :
    m9t09_04ba_odBoxOk 2
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_255 :
    m9t09_04ba_odBoxOk 2
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_256 :
    m9t09_04ba_odBoxOk 2
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_257 :
    m9t09_04ba_odBoxOk 2
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_258 :
    m9t09_04ba_odBoxOk 2
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_259 :
    m9t09_04ba_odBoxOk 2
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_260 :
    m9t09_04ba_odBoxOk 2
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_261 :
    m9t09_04ba_odBoxOk 2
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_262 :
    m9t09_04ba_odBoxOk 2
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_263 :
    m9t09_04ba_odBoxOk 2
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_264 :
    m9t09_04ba_odBoxOk 2
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_265 :
    m9t09_04ba_odBoxOk 2
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_266 :
    m9t09_04ba_odBoxOk 2
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_267 :
    m9t09_04ba_odBoxOk 2
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_268 :
    m9t09_04ba_odBoxOk 2
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_269 :
    m9t09_04ba_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_270 :
    m9t09_04ba_odBoxOk 2
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_271 :
    m9t09_04ba_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_272 :
    m9t09_04ba_odBoxOk 2
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_273 :
    m9t09_04ba_odBoxOk 2
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_274 :
    m9t09_04ba_odBoxOk 2
      ⟨241, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_275 :
    m9t09_04ba_odBoxOk 2
      ⟨243, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_276 :
    m9t09_04ba_odBoxOk 2
      ⟨245, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_277 :
    m9t09_04ba_odBoxOk 2
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_278 :
    m9t09_04ba_odBoxOk 2
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_279 :
    m9t09_04ba_odBoxOk 2
      ⟨251, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_280 :
    m9t09_04ba_odBoxOk 2
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_281 :
    m9t09_04ba_odBoxOk 2
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_282 :
    m9t09_04ba_odBoxOk 2
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_283 :
    m9t09_04ba_odBoxOk 2
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_284 :
    m9t09_04ba_odBoxOk 2
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_285 :
    m9t09_04ba_odBoxOk 2
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_286 :
    m9t09_04ba_odBoxOk 2
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_287 :
    m9t09_04ba_odBoxOk 2
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_288 :
    m9t09_04ba_odBoxOk 2
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_289 :
    m9t09_04ba_odBoxOk 2
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_290 :
    m9t09_04ba_odBoxOk 2
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_291 :
    m9t09_04ba_odBoxOk 2
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_292 :
    m9t09_04ba_odBoxOk 2
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_293 :
    m9t09_04ba_odBoxOk 2
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_294 :
    m9t09_04ba_odBoxOk 2
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_295 :
    m9t09_04ba_odBoxOk 2
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_296 :
    m9t09_04ba_odBoxOk 2
      ⟨285, 289, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_297 :
    m9t09_04ba_odBoxOk 2
      ⟨289, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_298 :
    m9t09_04ba_odBoxOk 2
      ⟨293, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_299 :
    m9t09_04ba_odBoxOk 2
      ⟨297, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_300 :
    m9t09_04ba_odBoxOk 2
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_301 :
    m9t09_04ba_odBoxOk 2
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_302 :
    m9t09_04ba_odBoxOk 2
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_303 :
    m9t09_04ba_odBoxOk 2
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_304 :
    m9t09_04ba_odBoxOk 2
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_305 :
    m9t09_04ba_odBoxOk 2
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_306 :
    m9t09_04ba_odBoxOk 2
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_307 :
    m9t09_04ba_odBoxOk 2
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_308 :
    m9t09_04ba_odBoxOk 2
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_309 :
    m9t09_04ba_odBoxOk 2
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_310 :
    m9t09_04ba_odBoxOk 2
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_311 :
    m9t09_04ba_odBoxOk 2
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_312 :
    m9t09_04ba_odBoxOk 2
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_313 :
    m9t09_04ba_odBoxOk 2
      ⟨353, 357, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_314 :
    m9t09_04ba_odBoxOk 2
      ⟨357, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_315 :
    m9t09_04ba_odBoxOk 2
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_316 :
    m9t09_04ba_odBoxOk 2
      ⟨373, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_317 :
    m9t09_04ba_odBoxOk 2
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_318 :
    m9t09_04ba_odBoxOk 2
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_319 :
    m9t09_04ba_odBoxOk 2
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_320 :
    m9t09_04ba_odBoxOk 2
      ⟨405, 413, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_321 :
    m9t09_04ba_odBoxOk 2
      ⟨413, 421, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_322 :
    m9t09_04ba_odBoxOk 2
      ⟨421, 429, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_323 :
    m9t09_04ba_odBoxOk 2
      ⟨429, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_324 :
    m9t09_04ba_odBoxOk 2
      ⟨437, 445, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_325 :
    m9t09_04ba_odBoxOk 2
      ⟨445, 453, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_326 :
    m9t09_04ba_odBoxOk 2
      ⟨453, 461, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_327 :
    m9t09_04ba_odBoxOk 2
      ⟨461, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_328 :
    m9t09_04ba_odBoxOk 2
      ⟨469, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_329 :
    m9t09_04ba_odBoxOk 2
      ⟨477, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_330 :
    m9t09_04ba_odBoxOk 2
      ⟨485, 501, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_331 :
    m9t09_04ba_odBoxOk 2
      ⟨501, 517, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_332 :
    m9t09_04ba_odBoxOk 2
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_333 :
    m9t09_04ba_odBoxOk 2
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_334 :
    m9t09_04ba_odBoxOk 2
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_335 :
    m9t09_04ba_odBoxOk 2
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_336 :
    m9t09_04ba_odBoxOk 2
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_337 :
    m9t09_04ba_odBoxOk 2
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_338 :
    m9t09_04ba_odBoxOk 2
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_339 :
    m9t09_04ba_odBoxOk 2
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_340 :
    m9t09_04ba_odBoxOk 2
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_341 :
    m9t09_04ba_odBoxOk 2
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_342 :
    m9t09_04ba_odBoxOk 2
      ⟨677, 693, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_343 :
    m9t09_04ba_odBoxOk 2
      ⟨693, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_344 :
    m9t09_04ba_odBoxOk 2
      ⟨709, 725, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_345 :
    m9t09_04ba_odBoxOk 2
      ⟨725, 741, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_346 :
    m9t09_04ba_odBoxOk 2
      ⟨741, 773, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_347 :
    m9t09_04ba_odBoxOk 2
      ⟨773, 805, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_348 :
    m9t09_04ba_odBoxOk 2
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_349 :
    m9t09_04ba_odBoxOk 2
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_350 :
    m9t09_04ba_odBoxOk 2
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_351 :
    m9t09_04ba_odBoxOk 2
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_352 :
    m9t09_04ba_odBoxOk 2
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_353 :
    m9t09_04ba_odBoxOk 2
      ⟨965, 997, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_354 :
    m9t09_04ba_odBoxOk 2
      ⟨997, 1029, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_355 :
    m9t09_04ba_odBoxOk 2
      ⟨1029, 1061, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_356 :
    m9t09_04ba_odBoxOk 2
      ⟨1061, 1093, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_357 :
    m9t09_04ba_odBoxOk 2
      ⟨1093, 1125, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_358 :
    m9t09_04ba_odBoxOk 2
      ⟨1125, 1157, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_359 :
    m9t09_04ba_odBoxOk 2
      ⟨1157, 1189, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_360 :
    m9t09_04ba_odBoxOk 2
      ⟨1189, 1221, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_361 :
    m9t09_04ba_odBoxOk 2
      ⟨1221, 1285, 32, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_362 :
    m9t09_04ba_odBoxOk 2
      ⟨1285, 1349, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_363 :
    m9t09_04ba_odBoxOk 2
      ⟨1349, 1413, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_364 :
    m9t09_04ba_odBoxOk 2
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_365 :
    m9t09_04ba_odBoxOk 2
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      521 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      3 1 (m9t09_04ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_59 <|
  hr
private theorem m9t09_04ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      581 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      521 128 (m9t09_04ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_119 <|
  hr
private theorem m9t09_04ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      329 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      581 128 (m9t09_04ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_179 <|
  hr
private theorem m9t09_04ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      207 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      329 64 (m9t09_04ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_239 <|
  hr
private theorem m9t09_04ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      301 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      207 32 (m9t09_04ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_299 <|
  hr
private theorem m9t09_04ba_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      1189 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      301 32 (m9t09_04ba_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_359 <|
  hr
private theorem m9t09_04ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      1189 32 m9t09_04ba_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04ba_od2_365 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04ba_pPos m9t09_04ba_pNeg m9t09_04ba_pPosCol m9t09_04ba_pNegCol
      2066 2067 5600 5602 4000 2
      48 1
      3 1 m9t09_04ba_od2_boxes = true :=
  m9t09_04ba_od2_ok_s0 <|
  m9t09_04ba_od2_ok_s1 <|
  m9t09_04ba_od2_ok_s2 <|
  m9t09_04ba_od2_ok_s3 <|
  m9t09_04ba_od2_ok_s4 <|
  m9t09_04ba_od2_ok_s5 <|
  m9t09_04ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
