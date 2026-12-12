/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0605bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.3945,1.39475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t06_05bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_05bba_od2_0 :
    m9t06_05bba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_1 :
    m9t06_05bba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_2 :
    m9t06_05bba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_3 :
    m9t06_05bba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_4 :
    m9t06_05bba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_5 :
    m9t06_05bba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_6 :
    m9t06_05bba_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_7 :
    m9t06_05bba_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_8 :
    m9t06_05bba_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_9 :
    m9t06_05bba_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_10 :
    m9t06_05bba_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_11 :
    m9t06_05bba_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_12 :
    m9t06_05bba_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_13 :
    m9t06_05bba_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_14 :
    m9t06_05bba_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_15 :
    m9t06_05bba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_16 :
    m9t06_05bba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_17 :
    m9t06_05bba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_18 :
    m9t06_05bba_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_19 :
    m9t06_05bba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_20 :
    m9t06_05bba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_21 :
    m9t06_05bba_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_22 :
    m9t06_05bba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_23 :
    m9t06_05bba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_24 :
    m9t06_05bba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_25 :
    m9t06_05bba_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_26 :
    m9t06_05bba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_27 :
    m9t06_05bba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_28 :
    m9t06_05bba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_29 :
    m9t06_05bba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_30 :
    m9t06_05bba_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_31 :
    m9t06_05bba_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_32 :
    m9t06_05bba_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_33 :
    m9t06_05bba_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_34 :
    m9t06_05bba_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_35 :
    m9t06_05bba_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_36 :
    m9t06_05bba_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_37 :
    m9t06_05bba_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_38 :
    m9t06_05bba_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_39 :
    m9t06_05bba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_40 :
    m9t06_05bba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_41 :
    m9t06_05bba_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_42 :
    m9t06_05bba_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_43 :
    m9t06_05bba_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_44 :
    m9t06_05bba_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_45 :
    m9t06_05bba_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_46 :
    m9t06_05bba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_47 :
    m9t06_05bba_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_48 :
    m9t06_05bba_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_49 :
    m9t06_05bba_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_50 :
    m9t06_05bba_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_51 :
    m9t06_05bba_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_52 :
    m9t06_05bba_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_53 :
    m9t06_05bba_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_54 :
    m9t06_05bba_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_55 :
    m9t06_05bba_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_56 :
    m9t06_05bba_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_57 :
    m9t06_05bba_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_58 :
    m9t06_05bba_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_59 :
    m9t06_05bba_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_60 :
    m9t06_05bba_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_61 :
    m9t06_05bba_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_62 :
    m9t06_05bba_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_63 :
    m9t06_05bba_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_64 :
    m9t06_05bba_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_65 :
    m9t06_05bba_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_66 :
    m9t06_05bba_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_67 :
    m9t06_05bba_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_68 :
    m9t06_05bba_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_69 :
    m9t06_05bba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_70 :
    m9t06_05bba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_71 :
    m9t06_05bba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_72 :
    m9t06_05bba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_73 :
    m9t06_05bba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_74 :
    m9t06_05bba_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_75 :
    m9t06_05bba_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_76 :
    m9t06_05bba_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_77 :
    m9t06_05bba_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_78 :
    m9t06_05bba_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_79 :
    m9t06_05bba_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_80 :
    m9t06_05bba_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_81 :
    m9t06_05bba_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_82 :
    m9t06_05bba_odBoxOk 2
      ⟨549, 551, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_83 :
    m9t06_05bba_odBoxOk 2
      ⟨551, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_84 :
    m9t06_05bba_odBoxOk 2
      ⟨553, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_85 :
    m9t06_05bba_odBoxOk 2
      ⟨555, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_86 :
    m9t06_05bba_odBoxOk 2
      ⟨557, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_87 :
    m9t06_05bba_odBoxOk 2
      ⟨559, 561, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_88 :
    m9t06_05bba_odBoxOk 2
      ⟨561, 563, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_89 :
    m9t06_05bba_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_90 :
    m9t06_05bba_odBoxOk 2
      ⟨565, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_91 :
    m9t06_05bba_odBoxOk 2
      ⟨567, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_92 :
    m9t06_05bba_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_93 :
    m9t06_05bba_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_94 :
    m9t06_05bba_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_95 :
    m9t06_05bba_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_96 :
    m9t06_05bba_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_97 :
    m9t06_05bba_odBoxOk 2
      ⟨579, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_98 :
    m9t06_05bba_odBoxOk 2
      ⟨581, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_99 :
    m9t06_05bba_odBoxOk 2
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_100 :
    m9t06_05bba_odBoxOk 2
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_101 :
    m9t06_05bba_odBoxOk 2
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_102 :
    m9t06_05bba_odBoxOk 2
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_103 :
    m9t06_05bba_odBoxOk 2
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_104 :
    m9t06_05bba_odBoxOk 2
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_105 :
    m9t06_05bba_odBoxOk 2
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_106 :
    m9t06_05bba_odBoxOk 2
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_107 :
    m9t06_05bba_odBoxOk 2
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_108 :
    m9t06_05bba_odBoxOk 2
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_109 :
    m9t06_05bba_odBoxOk 2
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_110 :
    m9t06_05bba_odBoxOk 2
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_111 :
    m9t06_05bba_odBoxOk 2
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_112 :
    m9t06_05bba_odBoxOk 2
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_113 :
    m9t06_05bba_odBoxOk 2
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_114 :
    m9t06_05bba_odBoxOk 2
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_115 :
    m9t06_05bba_odBoxOk 2
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_116 :
    m9t06_05bba_odBoxOk 2
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_117 :
    m9t06_05bba_odBoxOk 2
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_118 :
    m9t06_05bba_odBoxOk 2
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_119 :
    m9t06_05bba_odBoxOk 2
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_120 :
    m9t06_05bba_odBoxOk 2
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_121 :
    m9t06_05bba_odBoxOk 2
      ⟨627, 629, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_122 :
    m9t06_05bba_odBoxOk 2
      ⟨629, 631, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_123 :
    m9t06_05bba_odBoxOk 2
      ⟨631, 633, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_124 :
    m9t06_05bba_odBoxOk 2
      ⟨633, 635, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_125 :
    m9t06_05bba_odBoxOk 2
      ⟨635, 637, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_126 :
    m9t06_05bba_odBoxOk 2
      ⟨637, 639, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_127 :
    m9t06_05bba_odBoxOk 2
      ⟨639, 641, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_128 :
    m9t06_05bba_odBoxOk 2
      ⟨641, 643, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_129 :
    m9t06_05bba_odBoxOk 2
      ⟨643, 645, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_130 :
    m9t06_05bba_odBoxOk 2
      ⟨645, 647, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_131 :
    m9t06_05bba_odBoxOk 2
      ⟨647, 649, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_132 :
    m9t06_05bba_odBoxOk 2
      ⟨649, 651, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_133 :
    m9t06_05bba_odBoxOk 2
      ⟨651, 653, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_134 :
    m9t06_05bba_odBoxOk 2
      ⟨653, 655, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_135 :
    m9t06_05bba_odBoxOk 2
      ⟨655, 657, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_136 :
    m9t06_05bba_odBoxOk 2
      ⟨657, 659, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_137 :
    m9t06_05bba_odBoxOk 2
      ⟨659, 661, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_138 :
    m9t06_05bba_odBoxOk 2
      ⟨661, 663, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_139 :
    m9t06_05bba_odBoxOk 2
      ⟨663, 665, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_140 :
    m9t06_05bba_odBoxOk 2
      ⟨665, 667, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_141 :
    m9t06_05bba_odBoxOk 2
      ⟨667, 669, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_142 :
    m9t06_05bba_odBoxOk 2
      ⟨669, 671, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_143 :
    m9t06_05bba_odBoxOk 2
      ⟨671, 673, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_144 :
    m9t06_05bba_odBoxOk 2
      ⟨673, 675, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_145 :
    m9t06_05bba_odBoxOk 2
      ⟨675, 677, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_146 :
    m9t06_05bba_odBoxOk 2
      ⟨677, 679, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_147 :
    m9t06_05bba_odBoxOk 2
      ⟨679, 681, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_148 :
    m9t06_05bba_odBoxOk 2
      ⟨681, 683, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_149 :
    m9t06_05bba_odBoxOk 2
      ⟨683, 685, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_150 :
    m9t06_05bba_odBoxOk 2
      ⟨685, 687, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_151 :
    m9t06_05bba_odBoxOk 2
      ⟨687, 689, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_152 :
    m9t06_05bba_odBoxOk 2
      ⟨689, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_153 :
    m9t06_05bba_odBoxOk 2
      ⟨691, 693, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_154 :
    m9t06_05bba_odBoxOk 2
      ⟨693, 695, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_155 :
    m9t06_05bba_odBoxOk 2
      ⟨695, 697, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_156 :
    m9t06_05bba_odBoxOk 2
      ⟨697, 699, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_157 :
    m9t06_05bba_odBoxOk 2
      ⟨699, 701, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_158 :
    m9t06_05bba_odBoxOk 2
      ⟨701, 703, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_159 :
    m9t06_05bba_odBoxOk 2
      ⟨703, 705, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_160 :
    m9t06_05bba_odBoxOk 2
      ⟨705, 707, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_161 :
    m9t06_05bba_odBoxOk 2
      ⟨707, 709, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_162 :
    m9t06_05bba_odBoxOk 2
      ⟨709, 711, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_163 :
    m9t06_05bba_odBoxOk 2
      ⟨711, 713, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_164 :
    m9t06_05bba_odBoxOk 2
      ⟨713, 715, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_165 :
    m9t06_05bba_odBoxOk 2
      ⟨715, 717, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_166 :
    m9t06_05bba_odBoxOk 2
      ⟨717, 719, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_167 :
    m9t06_05bba_odBoxOk 2
      ⟨719, 721, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_168 :
    m9t06_05bba_odBoxOk 2
      ⟨721, 723, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_169 :
    m9t06_05bba_odBoxOk 2
      ⟨723, 725, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_170 :
    m9t06_05bba_odBoxOk 2
      ⟨725, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_171 :
    m9t06_05bba_odBoxOk 2
      ⟨727, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_172 :
    m9t06_05bba_odBoxOk 2
      ⟨729, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_173 :
    m9t06_05bba_odBoxOk 2
      ⟨731, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_174 :
    m9t06_05bba_odBoxOk 2
      ⟨733, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_175 :
    m9t06_05bba_odBoxOk 2
      ⟨735, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_176 :
    m9t06_05bba_odBoxOk 2
      ⟨737, 739, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_177 :
    m9t06_05bba_odBoxOk 2
      ⟨739, 741, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_178 :
    m9t06_05bba_odBoxOk 2
      ⟨741, 743, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_179 :
    m9t06_05bba_odBoxOk 2
      ⟨743, 745, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_180 :
    m9t06_05bba_odBoxOk 2
      ⟨745, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_181 :
    m9t06_05bba_odBoxOk 2
      ⟨747, 749, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_182 :
    m9t06_05bba_odBoxOk 2
      ⟨749, 751, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_183 :
    m9t06_05bba_odBoxOk 2
      ⟨751, 753, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_184 :
    m9t06_05bba_odBoxOk 2
      ⟨753, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_185 :
    m9t06_05bba_odBoxOk 2
      ⟨755, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_186 :
    m9t06_05bba_odBoxOk 2
      ⟨757, 759, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_187 :
    m9t06_05bba_odBoxOk 2
      ⟨759, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_188 :
    m9t06_05bba_odBoxOk 2
      ⟨761, 763, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_189 :
    m9t06_05bba_odBoxOk 2
      ⟨763, 765, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_190 :
    m9t06_05bba_odBoxOk 2
      ⟨765, 767, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_191 :
    m9t06_05bba_odBoxOk 2
      ⟨767, 769, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_192 :
    m9t06_05bba_odBoxOk 2
      ⟨769, 771, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_193 :
    m9t06_05bba_odBoxOk 2
      ⟨771, 773, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_194 :
    m9t06_05bba_odBoxOk 2
      ⟨773, 775, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_195 :
    m9t06_05bba_odBoxOk 2
      ⟨775, 777, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_196 :
    m9t06_05bba_odBoxOk 2
      ⟨777, 779, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_197 :
    m9t06_05bba_odBoxOk 2
      ⟨779, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_198 :
    m9t06_05bba_odBoxOk 2
      ⟨781, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_199 :
    m9t06_05bba_odBoxOk 2
      ⟨783, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_200 :
    m9t06_05bba_odBoxOk 2
      ⟨785, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_201 :
    m9t06_05bba_odBoxOk 2
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_202 :
    m9t06_05bba_odBoxOk 2
      ⟨789, 791, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_203 :
    m9t06_05bba_odBoxOk 2
      ⟨791, 793, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_204 :
    m9t06_05bba_odBoxOk 2
      ⟨793, 795, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_205 :
    m9t06_05bba_odBoxOk 2
      ⟨795, 796, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_206 :
    m9t06_05bba_odBoxOk 2
      ⟨796, 797, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_207 :
    m9t06_05bba_odBoxOk 2
      ⟨797, 798, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_208 :
    m9t06_05bba_odBoxOk 2
      ⟨798, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_209 :
    m9t06_05bba_odBoxOk 2
      ⟨799, 800, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_210 :
    m9t06_05bba_odBoxOk 2
      ⟨800, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_211 :
    m9t06_05bba_odBoxOk 2
      ⟨801, 802, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_212 :
    m9t06_05bba_odBoxOk 2
      ⟨802, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_213 :
    m9t06_05bba_odBoxOk 2
      ⟨803, 804, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_214 :
    m9t06_05bba_odBoxOk 2
      ⟨804, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_215 :
    m9t06_05bba_odBoxOk 2
      ⟨805, 806, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_216 :
    m9t06_05bba_odBoxOk 2
      ⟨806, 807, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_217 :
    m9t06_05bba_odBoxOk 2
      ⟨807, 808, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_218 :
    m9t06_05bba_odBoxOk 2
      ⟨808, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_219 :
    m9t06_05bba_odBoxOk 2
      ⟨809, 810, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_220 :
    m9t06_05bba_odBoxOk 2
      ⟨810, 811, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_221 :
    m9t06_05bba_odBoxOk 2
      ⟨811, 812, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_222 :
    m9t06_05bba_odBoxOk 2
      ⟨812, 813, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_223 :
    m9t06_05bba_odBoxOk 2
      ⟨813, 814, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_224 :
    m9t06_05bba_odBoxOk 2
      ⟨814, 815, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_225 :
    m9t06_05bba_odBoxOk 2
      ⟨815, 816, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_226 :
    m9t06_05bba_odBoxOk 2
      ⟨816, 817, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_227 :
    m9t06_05bba_odBoxOk 2
      ⟨817, 818, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_228 :
    m9t06_05bba_odBoxOk 2
      ⟨818, 819, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_229 :
    m9t06_05bba_odBoxOk 2
      ⟨819, 820, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_230 :
    m9t06_05bba_odBoxOk 2
      ⟨820, 821, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_231 :
    m9t06_05bba_odBoxOk 2
      ⟨821, 822, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_232 :
    m9t06_05bba_odBoxOk 2
      ⟨822, 823, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_233 :
    m9t06_05bba_odBoxOk 2
      ⟨823, 824, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_234 :
    m9t06_05bba_odBoxOk 2
      ⟨824, 825, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_235 :
    m9t06_05bba_odBoxOk 2
      ⟨825, 826, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_236 :
    m9t06_05bba_odBoxOk 2
      ⟨826, 827, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_237 :
    m9t06_05bba_odBoxOk 2
      ⟨827, 828, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_238 :
    m9t06_05bba_odBoxOk 2
      ⟨828, 829, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_239 :
    m9t06_05bba_odBoxOk 2
      ⟨829, 831, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_240 :
    m9t06_05bba_odBoxOk 2
      ⟨831, 833, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_241 :
    m9t06_05bba_odBoxOk 2
      ⟨833, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_242 :
    m9t06_05bba_odBoxOk 2
      ⟨835, 837, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_243 :
    m9t06_05bba_odBoxOk 2
      ⟨837, 839, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_244 :
    m9t06_05bba_odBoxOk 2
      ⟨839, 841, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_245 :
    m9t06_05bba_odBoxOk 2
      ⟨841, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_246 :
    m9t06_05bba_odBoxOk 2
      ⟨843, 845, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_247 :
    m9t06_05bba_odBoxOk 2
      ⟨845, 847, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_248 :
    m9t06_05bba_odBoxOk 2
      ⟨847, 849, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_249 :
    m9t06_05bba_odBoxOk 2
      ⟨849, 851, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_250 :
    m9t06_05bba_odBoxOk 2
      ⟨851, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_251 :
    m9t06_05bba_odBoxOk 2
      ⟨853, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_252 :
    m9t06_05bba_odBoxOk 2
      ⟨855, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_253 :
    m9t06_05bba_odBoxOk 2
      ⟨857, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_254 :
    m9t06_05bba_odBoxOk 2
      ⟨859, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_255 :
    m9t06_05bba_odBoxOk 2
      ⟨861, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_256 :
    m9t06_05bba_odBoxOk 2
      ⟨863, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_257 :
    m9t06_05bba_odBoxOk 2
      ⟨865, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_258 :
    m9t06_05bba_odBoxOk 2
      ⟨867, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_259 :
    m9t06_05bba_odBoxOk 2
      ⟨869, 873, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_260 :
    m9t06_05bba_odBoxOk 2
      ⟨873, 877, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_261 :
    m9t06_05bba_odBoxOk 2
      ⟨877, 881, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_262 :
    m9t06_05bba_odBoxOk 2
      ⟨881, 885, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_263 :
    m9t06_05bba_odBoxOk 2
      ⟨885, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_264 :
    m9t06_05bba_odBoxOk 2
      ⟨889, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_265 :
    m9t06_05bba_odBoxOk 2
      ⟨893, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_266 :
    m9t06_05bba_odBoxOk 2
      ⟨897, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_267 :
    m9t06_05bba_odBoxOk 2
      ⟨901, 905, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_268 :
    m9t06_05bba_odBoxOk 2
      ⟨905, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_269 :
    m9t06_05bba_odBoxOk 2
      ⟨909, 913, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_270 :
    m9t06_05bba_odBoxOk 2
      ⟨913, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_271 :
    m9t06_05bba_odBoxOk 2
      ⟨917, 921, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_272 :
    m9t06_05bba_odBoxOk 2
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_273 :
    m9t06_05bba_odBoxOk 2
      ⟨925, 929, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_274 :
    m9t06_05bba_odBoxOk 2
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_275 :
    m9t06_05bba_odBoxOk 2
      ⟨933, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_276 :
    m9t06_05bba_odBoxOk 2
      ⟨937, 945, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_277 :
    m9t06_05bba_odBoxOk 2
      ⟨945, 953, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_278 :
    m9t06_05bba_odBoxOk 2
      ⟨953, 961, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_279 :
    m9t06_05bba_odBoxOk 2
      ⟨961, 969, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_280 :
    m9t06_05bba_odBoxOk 2
      ⟨969, 977, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_281 :
    m9t06_05bba_odBoxOk 2
      ⟨977, 985, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_282 :
    m9t06_05bba_odBoxOk 2
      ⟨985, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_283 :
    m9t06_05bba_odBoxOk 2
      ⟨993, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_284 :
    m9t06_05bba_odBoxOk 2
      ⟨1001, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_285 :
    m9t06_05bba_odBoxOk 2
      ⟨1009, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_286 :
    m9t06_05bba_odBoxOk 2
      ⟨1017, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_287 :
    m9t06_05bba_odBoxOk 2
      ⟨1025, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_288 :
    m9t06_05bba_odBoxOk 2
      ⟨1033, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_289 :
    m9t06_05bba_odBoxOk 2
      ⟨1041, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_290 :
    m9t06_05bba_odBoxOk 2
      ⟨1049, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_291 :
    m9t06_05bba_odBoxOk 2
      ⟨1057, 1073, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_292 :
    m9t06_05bba_odBoxOk 2
      ⟨1073, 1089, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_293 :
    m9t06_05bba_odBoxOk 2
      ⟨1089, 1105, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_294 :
    m9t06_05bba_odBoxOk 2
      ⟨1105, 1121, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_295 :
    m9t06_05bba_odBoxOk 2
      ⟨1121, 1137, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_296 :
    m9t06_05bba_odBoxOk 2
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_297 :
    m9t06_05bba_odBoxOk 2
      ⟨1153, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_298 :
    m9t06_05bba_odBoxOk 2
      ⟨1169, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_299 :
    m9t06_05bba_odBoxOk 2
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_300 :
    m9t06_05bba_odBoxOk 2
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_301 :
    m9t06_05bba_odBoxOk 2
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_302 :
    m9t06_05bba_odBoxOk 2
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_303 :
    m9t06_05bba_odBoxOk 2
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_304 :
    m9t06_05bba_odBoxOk 2
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_305 :
    m9t06_05bba_odBoxOk 2
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_306 :
    m9t06_05bba_odBoxOk 2
      ⟨1297, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_307 :
    m9t06_05bba_odBoxOk 2
      ⟨1329, 1361, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_308 :
    m9t06_05bba_odBoxOk 2
      ⟨1361, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_309 :
    m9t06_05bba_odBoxOk 2
      ⟨1393, 1425, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_310 :
    m9t06_05bba_odBoxOk 2
      ⟨1425, 1457, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_311 :
    m9t06_05bba_odBoxOk 2
      ⟨1457, 1489, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_312 :
    m9t06_05bba_odBoxOk 2
      ⟨1489, 1521, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_313 :
    m9t06_05bba_odBoxOk 2
      ⟨1521, 1553, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_314 :
    m9t06_05bba_odBoxOk 2
      ⟨1553, 1585, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_315 :
    m9t06_05bba_odBoxOk 2
      ⟨1585, 1617, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_316 :
    m9t06_05bba_odBoxOk 2
      ⟨1617, 1649, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_317 :
    m9t06_05bba_odBoxOk 2
      ⟨1649, 1681, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_318 :
    m9t06_05bba_odBoxOk 2
      ⟨1681, 1713, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_319 :
    m9t06_05bba_odBoxOk 2
      ⟨1713, 1745, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_320 :
    m9t06_05bba_odBoxOk 2
      ⟨1745, 1777, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_321 :
    m9t06_05bba_odBoxOk 2
      ⟨1777, 1841, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_322 :
    m9t06_05bba_odBoxOk 2
      ⟨1841, 1905, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_323 :
    m9t06_05bba_odBoxOk 2
      ⟨1905, 1969, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_324 :
    m9t06_05bba_odBoxOk 2
      ⟨1969, 2033, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_325 :
    m9t06_05bba_odBoxOk 2
      ⟨2033, 2097, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_326 :
    m9t06_05bba_odBoxOk 2
      ⟨2097, 2161, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_327 :
    m9t06_05bba_odBoxOk 2
      ⟨2161, 2225, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_328 :
    m9t06_05bba_odBoxOk 2
      ⟨2225, 2289, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_329 :
    m9t06_05bba_odBoxOk 2
      ⟨2289, 2353, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_330 :
    m9t06_05bba_odBoxOk 2
      ⟨2353, 2417, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_331 :
    m9t06_05bba_odBoxOk 2
      ⟨2417, 2481, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_332 :
    m9t06_05bba_odBoxOk 2
      ⟨2481, 2545, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_333 :
    m9t06_05bba_odBoxOk 2
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_334 :
    m9t06_05bba_odBoxOk 2
      ⟨2609, 2673, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_335 :
    m9t06_05bba_odBoxOk 2
      ⟨2673, 2737, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_336 :
    m9t06_05bba_odBoxOk 2
      ⟨2737, 2801, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_337 :
    m9t06_05bba_odBoxOk 2
      ⟨2801, 2929, 128, 27, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_338 :
    m9t06_05bba_odBoxOk 2
      ⟨2929, 3057, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_339 :
    m9t06_05bba_odBoxOk 2
      ⟨3057, 3185, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_340 :
    m9t06_05bba_odBoxOk 2
      ⟨3185, 3313, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_341 :
    m9t06_05bba_odBoxOk 2
      ⟨3313, 3441, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_342 :
    m9t06_05bba_odBoxOk 2
      ⟨3441, 3569, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_343 :
    m9t06_05bba_odBoxOk 2
      ⟨3569, 3697, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_344 :
    m9t06_05bba_odBoxOk 2
      ⟨3697, 3825, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_345 :
    m9t06_05bba_odBoxOk 2
      ⟨3825, 3953, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_346 :
    m9t06_05bba_odBoxOk 2
      ⟨3953, 4081, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_347 :
    m9t06_05bba_odBoxOk 2
      ⟨4081, 4209, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_348 :
    m9t06_05bba_odBoxOk 2
      ⟨4209, 4337, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_349 :
    m9t06_05bba_odBoxOk 2
      ⟨4337, 4465, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_350 :
    m9t06_05bba_odBoxOk 2
      ⟨4465, 4593, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_351 :
    m9t06_05bba_odBoxOk 2
      ⟨4593, 4721, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_352 :
    m9t06_05bba_odBoxOk 2
      ⟨4721, 4849, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_353 :
    m9t06_05bba_odBoxOk 2
      ⟨4849, 4977, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_354 :
    m9t06_05bba_odBoxOk 2
      ⟨4977, 5105, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_355 :
    m9t06_05bba_odBoxOk 2
      ⟨5105, 5361, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_356 :
    m9t06_05bba_odBoxOk 2
      ⟨5361, 5617, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_357 :
    m9t06_05bba_odBoxOk 2
      ⟨5617, 5873, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_358 :
    m9t06_05bba_odBoxOk 2
      ⟨5873, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      527 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      3 1 (m9t06_05bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_59 <|
  hr
private theorem m9t06_05bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      625 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      527 128 (m9t06_05bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_119 <|
  hr
private theorem m9t06_05bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      745 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      625 128 (m9t06_05bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_179 <|
  hr
private theorem m9t06_05bba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      831 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      745 128 (m9t06_05bba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_239 <|
  hr
private theorem m9t06_05bba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      1201 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      831 128 (m9t06_05bba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_299 <|
  hr
private theorem m9t06_05bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      1201 128 m9t06_05bba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05bba_od2_358 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_05bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05bba_pPos m9t06_05bba_pNeg m9t06_05bba_pPosCol m9t06_05bba_pNegCol
      2067 2068 5578 5579 4000 2
      48 1
      3 1 m9t06_05bba_od2_boxes = true :=
  m9t06_05bba_od2_ok_s0 <|
  m9t06_05bba_od2_ok_s1 <|
  m9t06_05bba_od2_ok_s2 <|
  m9t06_05bba_od2_ok_s3 <|
  m9t06_05bba_od2_ok_s4 <|
  m9t06_05bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
