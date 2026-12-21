/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od2_s0_0 :
    pcp123_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_1 :
    pcp123_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_2 :
    pcp123_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_3 :
    pcp123_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_4 :
    pcp123_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_5 :
    pcp123_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_6 :
    pcp123_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_7 :
    pcp123_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_8 :
    pcp123_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_9 :
    pcp123_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_10 :
    pcp123_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_11 :
    pcp123_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_12 :
    pcp123_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_13 :
    pcp123_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_14 :
    pcp123_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_15 :
    pcp123_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_16 :
    pcp123_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_17 :
    pcp123_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_18 :
    pcp123_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_19 :
    pcp123_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_20 :
    pcp123_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_21 :
    pcp123_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_22 :
    pcp123_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_23 :
    pcp123_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_24 :
    pcp123_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_25 :
    pcp123_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_26 :
    pcp123_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_27 :
    pcp123_odBoxOk 2
      ⟨247, 248, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_28 :
    pcp123_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_29 :
    pcp123_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_30 :
    pcp123_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_31 :
    pcp123_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_32 :
    pcp123_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_33 :
    pcp123_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_34 :
    pcp123_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_35 :
    pcp123_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_36 :
    pcp123_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_37 :
    pcp123_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_38 :
    pcp123_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_39 :
    pcp123_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_40 :
    pcp123_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_41 :
    pcp123_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_42 :
    pcp123_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_43 :
    pcp123_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_44 :
    pcp123_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_45 :
    pcp123_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_46 :
    pcp123_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_47 :
    pcp123_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_48 :
    pcp123_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_49 :
    pcp123_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_50 :
    pcp123_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_51 :
    pcp123_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_52 :
    pcp123_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_53 :
    pcp123_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_54 :
    pcp123_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_55 :
    pcp123_odBoxOk 2
      ⟨523, 525, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_56 :
    pcp123_odBoxOk 2
      ⟨525, 527, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_57 :
    pcp123_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_58 :
    pcp123_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_59 :
    pcp123_odBoxOk 2
      ⟨531, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_60 :
    pcp123_odBoxOk 2
      ⟨533, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_61 :
    pcp123_odBoxOk 2
      ⟨535, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_62 :
    pcp123_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_63 :
    pcp123_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_64 :
    pcp123_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_65 :
    pcp123_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_66 :
    pcp123_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_67 :
    pcp123_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_68 :
    pcp123_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_69 :
    pcp123_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_70 :
    pcp123_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_71 :
    pcp123_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_72 :
    pcp123_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_73 :
    pcp123_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_74 :
    pcp123_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_75 :
    pcp123_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_76 :
    pcp123_odBoxOk 2
      ⟨565, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_77 :
    pcp123_odBoxOk 2
      ⟨567, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_78 :
    pcp123_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_79 :
    pcp123_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_80 :
    pcp123_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_81 :
    pcp123_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_82 :
    pcp123_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_83 :
    pcp123_odBoxOk 2
      ⟨579, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_84 :
    pcp123_odBoxOk 2
      ⟨581, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_85 :
    pcp123_odBoxOk 2
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_86 :
    pcp123_odBoxOk 2
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_87 :
    pcp123_odBoxOk 2
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_88 :
    pcp123_odBoxOk 2
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_89 :
    pcp123_odBoxOk 2
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_90 :
    pcp123_odBoxOk 2
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_91 :
    pcp123_odBoxOk 2
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_92 :
    pcp123_odBoxOk 2
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_93 :
    pcp123_odBoxOk 2
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_94 :
    pcp123_odBoxOk 2
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_95 :
    pcp123_odBoxOk 2
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_96 :
    pcp123_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_97 :
    pcp123_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_98 :
    pcp123_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_99 :
    pcp123_odBoxOk 2
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_100 :
    pcp123_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_101 :
    pcp123_odBoxOk 2
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_102 :
    pcp123_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_103 :
    pcp123_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_104 :
    pcp123_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_105 :
    pcp123_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_106 :
    pcp123_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_107 :
    pcp123_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_108 :
    pcp123_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_109 :
    pcp123_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_110 :
    pcp123_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_111 :
    pcp123_odBoxOk 2
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_112 :
    pcp123_odBoxOk 2
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_113 :
    pcp123_odBoxOk 2
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_114 :
    pcp123_odBoxOk 2
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_115 :
    pcp123_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_116 :
    pcp123_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_117 :
    pcp123_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_118 :
    pcp123_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_119 :
    pcp123_odBoxOk 2
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_120 :
    pcp123_odBoxOk 2
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_121 :
    pcp123_odBoxOk 2
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_122 :
    pcp123_odBoxOk 2
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_123 :
    pcp123_odBoxOk 2
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_124 :
    pcp123_odBoxOk 2
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_125 :
    pcp123_odBoxOk 2
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_126 :
    pcp123_odBoxOk 2
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_127 :
    pcp123_odBoxOk 2
      ⟨667, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_128 :
    pcp123_odBoxOk 2
      ⟨669, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_129 :
    pcp123_odBoxOk 2
      ⟨671, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_130 :
    pcp123_odBoxOk 2
      ⟨673, 677, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_131 :
    pcp123_odBoxOk 2
      ⟨677, 681, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_132 :
    pcp123_odBoxOk 2
      ⟨681, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_133 :
    pcp123_odBoxOk 2
      ⟨685, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_134 :
    pcp123_odBoxOk 2
      ⟨689, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_135 :
    pcp123_odBoxOk 2
      ⟨693, 697, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_136 :
    pcp123_odBoxOk 2
      ⟨697, 701, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_137 :
    pcp123_odBoxOk 2
      ⟨701, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_138 :
    pcp123_odBoxOk 2
      ⟨705, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_139 :
    pcp123_odBoxOk 2
      ⟨709, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_140 :
    pcp123_odBoxOk 2
      ⟨713, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_141 :
    pcp123_odBoxOk 2
      ⟨717, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_142 :
    pcp123_odBoxOk 2
      ⟨721, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_143 :
    pcp123_odBoxOk 2
      ⟨725, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_144 :
    pcp123_odBoxOk 2
      ⟨729, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_145 :
    pcp123_odBoxOk 2
      ⟨733, 737, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_146 :
    pcp123_odBoxOk 2
      ⟨737, 741, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_147 :
    pcp123_odBoxOk 2
      ⟨741, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_148 :
    pcp123_odBoxOk 2
      ⟨745, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_149 :
    pcp123_odBoxOk 2
      ⟨749, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_150 :
    pcp123_odBoxOk 2
      ⟨753, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_151 :
    pcp123_odBoxOk 2
      ⟨757, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_152 :
    pcp123_odBoxOk 2
      ⟨761, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_153 :
    pcp123_odBoxOk 2
      ⟨765, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_154 :
    pcp123_odBoxOk 2
      ⟨769, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_155 :
    pcp123_odBoxOk 2
      ⟨773, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_156 :
    pcp123_odBoxOk 2
      ⟨777, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_157 :
    pcp123_odBoxOk 2
      ⟨781, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_158 :
    pcp123_odBoxOk 2
      ⟨785, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_159 :
    pcp123_odBoxOk 2
      ⟨789, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_160 :
    pcp123_odBoxOk 2
      ⟨793, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_161 :
    pcp123_odBoxOk 2
      ⟨797, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_162 :
    pcp123_odBoxOk 2
      ⟨801, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_163 :
    pcp123_odBoxOk 2
      ⟨805, 809, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_164 :
    pcp123_odBoxOk 2
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_165 :
    pcp123_odBoxOk 2
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_166 :
    pcp123_odBoxOk 2
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_167 :
    pcp123_odBoxOk 2
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_168 :
    pcp123_odBoxOk 2
      ⟨825, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_169 :
    pcp123_odBoxOk 2
      ⟨829, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_170 :
    pcp123_odBoxOk 2
      ⟨833, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_171 :
    pcp123_odBoxOk 2
      ⟨837, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_172 :
    pcp123_odBoxOk 2
      ⟨841, 845, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_173 :
    pcp123_odBoxOk 2
      ⟨845, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_174 :
    pcp123_odBoxOk 2
      ⟨849, 853, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_175 :
    pcp123_odBoxOk 2
      ⟨853, 857, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_176 :
    pcp123_odBoxOk 2
      ⟨857, 861, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_177 :
    pcp123_odBoxOk 2
      ⟨861, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_178 :
    pcp123_odBoxOk 2
      ⟨865, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_179 :
    pcp123_odBoxOk 2
      ⟨869, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_180 :
    pcp123_odBoxOk 2
      ⟨873, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_181 :
    pcp123_odBoxOk 2
      ⟨877, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_182 :
    pcp123_odBoxOk 2
      ⟨881, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_183 :
    pcp123_odBoxOk 2
      ⟨885, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_184 :
    pcp123_odBoxOk 2
      ⟨889, 893, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_185 :
    pcp123_odBoxOk 2
      ⟨893, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_186 :
    pcp123_odBoxOk 2
      ⟨897, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_187 :
    pcp123_odBoxOk 2
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_188 :
    pcp123_odBoxOk 2
      ⟨905, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_189 :
    pcp123_odBoxOk 2
      ⟨909, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_190 :
    pcp123_odBoxOk 2
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_191 :
    pcp123_odBoxOk 2
      ⟨917, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_192 :
    pcp123_odBoxOk 2
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_193 :
    pcp123_odBoxOk 2
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_194 :
    pcp123_odBoxOk 2
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_195 :
    pcp123_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_196 :
    pcp123_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_197 :
    pcp123_odBoxOk 2
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_198 :
    pcp123_odBoxOk 2
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_199 :
    pcp123_odBoxOk 2
      ⟨949, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_200 :
    pcp123_odBoxOk 2
      ⟨953, 961, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_201 :
    pcp123_odBoxOk 2
      ⟨961, 969, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_202 :
    pcp123_odBoxOk 2
      ⟨969, 977, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_203 :
    pcp123_odBoxOk 2
      ⟨977, 985, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_204 :
    pcp123_odBoxOk 2
      ⟨985, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_205 :
    pcp123_odBoxOk 2
      ⟨993, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_206 :
    pcp123_odBoxOk 2
      ⟨1001, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_207 :
    pcp123_odBoxOk 2
      ⟨1009, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_208 :
    pcp123_odBoxOk 2
      ⟨1017, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_209 :
    pcp123_odBoxOk 2
      ⟨1025, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_210 :
    pcp123_odBoxOk 2
      ⟨1033, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_211 :
    pcp123_odBoxOk 2
      ⟨1041, 1049, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_212 :
    pcp123_odBoxOk 2
      ⟨1049, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_213 :
    pcp123_odBoxOk 2
      ⟨1057, 1065, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_214 :
    pcp123_odBoxOk 2
      ⟨1065, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_215 :
    pcp123_odBoxOk 2
      ⟨1073, 1081, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_216 :
    pcp123_odBoxOk 2
      ⟨1081, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_217 :
    pcp123_odBoxOk 2
      ⟨1089, 1097, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_218 :
    pcp123_odBoxOk 2
      ⟨1097, 1113, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_219 :
    pcp123_odBoxOk 2
      ⟨1113, 1129, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_220 :
    pcp123_odBoxOk 2
      ⟨1129, 1145, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_221 :
    pcp123_odBoxOk 2
      ⟨1145, 1161, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_222 :
    pcp123_odBoxOk 2
      ⟨1161, 1177, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_223 :
    pcp123_odBoxOk 2
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_224 :
    pcp123_odBoxOk 2
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_225 :
    pcp123_odBoxOk 2
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_226 :
    pcp123_odBoxOk 2
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_227 :
    pcp123_odBoxOk 2
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_228 :
    pcp123_odBoxOk 2
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_229 :
    pcp123_odBoxOk 2
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_230 :
    pcp123_odBoxOk 2
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_231 :
    pcp123_odBoxOk 2
      ⟨1305, 1321, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_232 :
    pcp123_odBoxOk 2
      ⟨1321, 1337, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_233 :
    pcp123_odBoxOk 2
      ⟨1337, 1353, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_234 :
    pcp123_odBoxOk 2
      ⟨1353, 1369, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_235 :
    pcp123_odBoxOk 2
      ⟨1369, 1385, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_236 :
    pcp123_odBoxOk 2
      ⟨1385, 1417, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_237 :
    pcp123_odBoxOk 2
      ⟨1417, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_238 :
    pcp123_odBoxOk 2
      ⟨1449, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_239 :
    pcp123_odBoxOk 2
      ⟨1481, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_240 :
    pcp123_odBoxOk 2
      ⟨1513, 1545, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_241 :
    pcp123_odBoxOk 2
      ⟨1545, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_242 :
    pcp123_odBoxOk 2
      ⟨1577, 1609, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_243 :
    pcp123_odBoxOk 2
      ⟨1609, 1641, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_244 :
    pcp123_odBoxOk 2
      ⟨1641, 1673, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_245 :
    pcp123_odBoxOk 2
      ⟨1673, 1705, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_246 :
    pcp123_odBoxOk 2
      ⟨1705, 1737, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_247 :
    pcp123_odBoxOk 2
      ⟨1737, 1769, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_248 :
    pcp123_odBoxOk 2
      ⟨1769, 1801, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_249 :
    pcp123_odBoxOk 2
      ⟨1801, 1833, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_250 :
    pcp123_odBoxOk 2
      ⟨1833, 1865, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_251 :
    pcp123_odBoxOk 2
      ⟨1865, 1897, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_252 :
    pcp123_odBoxOk 2
      ⟨1897, 1929, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_253 :
    pcp123_odBoxOk 2
      ⟨1929, 1961, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_254 :
    pcp123_odBoxOk 2
      ⟨1961, 2025, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_255 :
    pcp123_odBoxOk 2
      ⟨2025, 2089, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_256 :
    pcp123_odBoxOk 2
      ⟨2089, 2153, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_257 :
    pcp123_odBoxOk 2
      ⟨2153, 2217, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_258 :
    pcp123_odBoxOk 2
      ⟨2217, 2281, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_259 :
    pcp123_odBoxOk 2
      ⟨2281, 2345, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_260 :
    pcp123_odBoxOk 2
      ⟨2345, 2409, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_261 :
    pcp123_odBoxOk 2
      ⟨2409, 2473, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_262 :
    pcp123_odBoxOk 2
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_263 :
    pcp123_odBoxOk 2
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_264 :
    pcp123_odBoxOk 2
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_265 :
    pcp123_odBoxOk 2
      ⟨2665, 2729, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_266 :
    pcp123_odBoxOk 2
      ⟨2729, 2793, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_267 :
    pcp123_odBoxOk 2
      ⟨2793, 2857, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_268 :
    pcp123_odBoxOk 2
      ⟨2857, 2921, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_269 :
    pcp123_odBoxOk 2
      ⟨2921, 2985, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_270 :
    pcp123_odBoxOk 2
      ⟨2985, 3049, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_271 :
    pcp123_odBoxOk 2
      ⟨3049, 3113, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_272 :
    pcp123_odBoxOk 2
      ⟨3113, 3241, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_273 :
    pcp123_odBoxOk 2
      ⟨3241, 3369, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_274 :
    pcp123_odBoxOk 2
      ⟨3369, 3497, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_275 :
    pcp123_odBoxOk 2
      ⟨3497, 3625, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_276 :
    pcp123_odBoxOk 2
      ⟨3625, 3753, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_277 :
    pcp123_odBoxOk 2
      ⟨3753, 3881, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_278 :
    pcp123_odBoxOk 2
      ⟨3881, 4009, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_279 :
    pcp123_odBoxOk 2
      ⟨4009, 4137, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_280 :
    pcp123_odBoxOk 2
      ⟨4137, 4265, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_281 :
    pcp123_odBoxOk 2
      ⟨4265, 4393, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_282 :
    pcp123_odBoxOk 2
      ⟨4393, 4521, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_283 :
    pcp123_odBoxOk 2
      ⟨4521, 4649, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_284 :
    pcp123_odBoxOk 2
      ⟨4649, 4777, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_285 :
    pcp123_odBoxOk 2
      ⟨4777, 4905, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_286 :
    pcp123_odBoxOk 2
      ⟨4905, 5033, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_287 :
    pcp123_odBoxOk 2
      ⟨5033, 5161, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_288 :
    pcp123_odBoxOk 2
      ⟨5161, 5289, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_289 :
    pcp123_odBoxOk 2
      ⟨5289, 5545, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_290 :
    pcp123_odBoxOk 2
      ⟨5545, 5801, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_291 :
    pcp123_odBoxOk 2
      ⟨11602, 11945, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od2_s0_292 :
    pcp123_odBoxOk 2
      ⟨11945, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od2_s0_boxes_c0 : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 10, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 12, 1, true⟩,
   ⟨55, 56, 16, 45, 14, 1, true⟩, ⟨112, 113, 32, 45, 13, 1, false⟩,
   ⟨113, 114, 32, 45, 13, 1, false⟩, ⟨114, 115, 32, 45, 14, 1, false⟩,
   ⟨230, 231, 64, 45, 12, 1, false⟩, ⟨231, 232, 64, 45, 12, 1, false⟩,
   ⟨232, 233, 64, 45, 12, 1, false⟩, ⟨233, 234, 64, 45, 12, 1, false⟩,
   ⟨234, 235, 64, 45, 12, 1, false⟩, ⟨235, 236, 64, 45, 12, 1, false⟩,
   ⟨236, 237, 64, 45, 13, 1, false⟩, ⟨237, 238, 64, 45, 13, 1, false⟩,
   ⟨238, 239, 64, 45, 13, 1, false⟩, ⟨239, 240, 64, 45, 13, 1, false⟩,
   ⟨240, 241, 64, 45, 13, 1, false⟩, ⟨241, 242, 64, 45, 13, 1, false⟩,
   ⟨242, 243, 64, 45, 14, 1, false⟩, ⟨243, 244, 64, 45, 14, 1, false⟩,
   ⟨244, 245, 64, 45, 14, 1, false⟩, ⟨245, 246, 64, 45, 15, 1, false⟩,
   ⟨246, 247, 64, 45, 15, 1, false⟩, ⟨247, 248, 64, 45, 16, 1, false⟩,
   ⟨496, 497, 128, 45, 14, 1, false⟩, ⟨497, 498, 128, 45, 14, 1, false⟩,
   ⟨498, 499, 128, 45, 14, 1, false⟩, ⟨499, 500, 128, 45, 14, 1, false⟩,
   ⟨500, 501, 128, 45, 14, 1, false⟩, ⟨501, 502, 128, 45, 14, 1, false⟩,
   ⟨502, 503, 128, 45, 14, 1, false⟩, ⟨503, 504, 128, 45, 14, 1, false⟩,
   ⟨504, 505, 128, 45, 14, 1, false⟩, ⟨505, 506, 128, 45, 14, 1, false⟩,
   ⟨506, 507, 128, 45, 14, 1, false⟩, ⟨507, 508, 128, 45, 14, 1, false⟩,
   ⟨508, 509, 128, 45, 14, 1, false⟩, ⟨509, 510, 128, 45, 14, 1, false⟩,
   ⟨510, 511, 128, 45, 14, 1, false⟩, ⟨511, 512, 128, 45, 14, 1, false⟩,
   ⟨512, 513, 128, 44, 14, 1, false⟩, ⟨513, 514, 128, 44, 14, 1, false⟩,
   ⟨514, 515, 128, 44, 14, 1, false⟩, ⟨515, 516, 128, 44, 14, 1, false⟩,
   ⟨516, 517, 128, 44, 14, 1, false⟩, ⟨517, 518, 128, 44, 14, 1, false⟩,
   ⟨518, 519, 128, 44, 14, 1, false⟩, ⟨519, 520, 128, 44, 14, 1, false⟩,
   ⟨520, 521, 128, 44, 14, 1, false⟩, ⟨521, 522, 128, 44, 14, 1, false⟩,
   ⟨522, 523, 128, 44, 14, 1, false⟩, ⟨523, 525, 128, 44, 17, 1, false⟩,
   ⟨525, 527, 128, 44, 16, 1, false⟩, ⟨527, 529, 128, 44, 15, 1, false⟩,
   ⟨529, 531, 128, 44, 15, 1, false⟩, ⟨531, 533, 128, 44, 15, 1, false⟩]
def pcp123_od2_s0_boxes_c1 : List OddFastBox :=
  [⟨533, 535, 128, 44, 15, 1, false⟩, ⟨535, 537, 128, 44, 15, 1, false⟩,
   ⟨537, 539, 128, 44, 15, 1, false⟩, ⟨539, 541, 128, 44, 15, 1, false⟩,
   ⟨541, 543, 128, 44, 14, 1, false⟩, ⟨543, 545, 128, 44, 14, 1, false⟩,
   ⟨545, 547, 128, 44, 14, 1, false⟩, ⟨547, 549, 128, 44, 14, 1, false⟩,
   ⟨549, 551, 128, 44, 14, 1, false⟩, ⟨551, 553, 128, 44, 14, 1, false⟩,
   ⟨553, 555, 128, 44, 14, 1, false⟩, ⟨555, 557, 128, 44, 14, 1, false⟩,
   ⟨557, 559, 128, 44, 14, 1, false⟩, ⟨559, 561, 128, 44, 14, 1, false⟩,
   ⟨561, 563, 128, 44, 14, 1, false⟩, ⟨563, 565, 128, 44, 14, 1, false⟩,
   ⟨565, 567, 128, 44, 14, 1, false⟩, ⟨567, 569, 128, 44, 14, 1, false⟩,
   ⟨569, 571, 128, 44, 14, 1, false⟩, ⟨571, 573, 128, 44, 14, 1, false⟩,
   ⟨573, 575, 128, 44, 14, 1, false⟩, ⟨575, 577, 128, 44, 14, 1, false⟩,
   ⟨577, 579, 128, 44, 14, 1, false⟩, ⟨579, 581, 128, 44, 14, 1, false⟩,
   ⟨581, 583, 128, 44, 14, 1, false⟩, ⟨583, 585, 128, 44, 14, 1, false⟩,
   ⟨585, 587, 128, 44, 14, 1, false⟩, ⟨587, 589, 128, 44, 14, 1, false⟩,
   ⟨589, 591, 128, 44, 14, 1, false⟩, ⟨591, 593, 128, 44, 14, 1, false⟩,
   ⟨593, 595, 128, 44, 14, 1, false⟩, ⟨595, 597, 128, 44, 14, 1, false⟩,
   ⟨597, 599, 128, 44, 14, 1, false⟩, ⟨599, 601, 128, 44, 14, 1, false⟩,
   ⟨601, 603, 128, 44, 14, 1, false⟩, ⟨603, 605, 128, 44, 14, 1, false⟩,
   ⟨605, 607, 128, 44, 13, 1, false⟩, ⟨607, 609, 128, 44, 13, 1, false⟩,
   ⟨609, 611, 128, 44, 13, 1, false⟩, ⟨611, 613, 128, 44, 13, 1, false⟩,
   ⟨613, 615, 128, 44, 13, 1, false⟩, ⟨615, 617, 128, 44, 13, 1, false⟩,
   ⟨617, 619, 128, 44, 13, 1, false⟩, ⟨619, 621, 128, 44, 13, 1, false⟩,
   ⟨621, 623, 128, 44, 13, 1, false⟩, ⟨623, 625, 128, 44, 13, 1, false⟩,
   ⟨625, 627, 128, 44, 13, 1, false⟩, ⟨627, 629, 128, 44, 13, 1, false⟩,
   ⟨629, 631, 128, 44, 13, 1, false⟩, ⟨631, 633, 128, 44, 13, 1, false⟩,
   ⟨633, 635, 128, 44, 13, 1, false⟩, ⟨635, 637, 128, 44, 12, 1, false⟩,
   ⟨637, 639, 128, 44, 12, 1, false⟩, ⟨639, 641, 128, 44, 12, 1, false⟩,
   ⟨641, 643, 128, 43, 12, 1, false⟩, ⟨643, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 647, 128, 43, 12, 1, false⟩, ⟨647, 649, 128, 43, 12, 1, false⟩,
   ⟨649, 651, 128, 43, 12, 1, false⟩, ⟨651, 653, 128, 43, 12, 1, false⟩]
def pcp123_od2_s0_boxes_c2 : List OddFastBox :=
  [⟨653, 655, 128, 43, 12, 1, false⟩, ⟨655, 657, 128, 43, 12, 1, false⟩,
   ⟨657, 659, 128, 43, 12, 1, false⟩, ⟨659, 661, 128, 43, 12, 1, false⟩,
   ⟨661, 663, 128, 43, 12, 1, false⟩, ⟨663, 665, 128, 43, 12, 1, false⟩,
   ⟨665, 667, 128, 43, 12, 1, false⟩, ⟨667, 669, 128, 43, 11, 1, false⟩,
   ⟨669, 671, 128, 43, 11, 1, false⟩, ⟨671, 673, 128, 43, 11, 1, false⟩,
   ⟨673, 677, 128, 43, 14, 1, false⟩, ⟨677, 681, 128, 43, 14, 1, false⟩,
   ⟨681, 685, 128, 43, 13, 1, false⟩, ⟨685, 689, 128, 43, 13, 1, false⟩,
   ⟨689, 693, 128, 43, 13, 1, false⟩, ⟨693, 697, 128, 43, 13, 1, false⟩,
   ⟨697, 701, 128, 43, 13, 1, false⟩, ⟨701, 705, 128, 43, 12, 1, false⟩,
   ⟨705, 709, 128, 43, 12, 1, false⟩, ⟨709, 713, 128, 43, 12, 1, false⟩,
   ⟨713, 717, 128, 43, 12, 1, false⟩, ⟨717, 721, 128, 43, 12, 1, false⟩,
   ⟨721, 725, 128, 43, 12, 1, false⟩, ⟨725, 729, 128, 43, 12, 1, false⟩,
   ⟨729, 733, 128, 43, 12, 1, false⟩, ⟨733, 737, 128, 43, 12, 1, false⟩,
   ⟨737, 741, 128, 43, 12, 1, false⟩, ⟨741, 745, 128, 43, 12, 1, false⟩,
   ⟨745, 749, 128, 43, 12, 1, false⟩, ⟨749, 753, 128, 43, 12, 1, false⟩,
   ⟨753, 757, 128, 43, 12, 1, false⟩, ⟨757, 761, 128, 43, 12, 1, false⟩,
   ⟨761, 765, 128, 43, 12, 1, false⟩, ⟨765, 769, 128, 43, 12, 1, false⟩,
   ⟨769, 773, 128, 42, 12, 1, false⟩, ⟨773, 777, 128, 42, 12, 1, false⟩,
   ⟨777, 781, 128, 42, 12, 1, false⟩, ⟨781, 785, 128, 42, 12, 1, false⟩,
   ⟨785, 789, 128, 42, 12, 1, false⟩, ⟨789, 793, 128, 42, 12, 1, false⟩,
   ⟨793, 797, 128, 42, 12, 1, false⟩, ⟨797, 801, 128, 42, 12, 1, false⟩,
   ⟨801, 805, 128, 42, 12, 1, false⟩, ⟨805, 809, 128, 42, 12, 1, false⟩,
   ⟨809, 813, 128, 42, 12, 1, false⟩, ⟨813, 817, 128, 42, 12, 1, false⟩,
   ⟨817, 821, 128, 42, 12, 1, false⟩, ⟨821, 825, 128, 42, 12, 1, false⟩,
   ⟨825, 829, 128, 42, 12, 1, false⟩, ⟨829, 833, 128, 42, 12, 1, false⟩,
   ⟨833, 837, 128, 42, 12, 1, false⟩, ⟨837, 841, 128, 42, 12, 1, false⟩,
   ⟨841, 845, 128, 42, 12, 1, false⟩, ⟨845, 849, 128, 42, 12, 1, false⟩,
   ⟨849, 853, 128, 42, 12, 1, false⟩, ⟨853, 857, 128, 42, 12, 1, false⟩,
   ⟨857, 861, 128, 42, 12, 1, false⟩, ⟨861, 865, 128, 42, 12, 1, false⟩,
   ⟨865, 869, 128, 42, 11, 1, false⟩, ⟨869, 873, 128, 42, 11, 1, false⟩]
def pcp123_od2_s0_boxes_c3 : List OddFastBox :=
  [⟨873, 877, 128, 42, 11, 1, false⟩, ⟨877, 881, 128, 42, 11, 1, false⟩,
   ⟨881, 885, 128, 42, 11, 1, false⟩, ⟨885, 889, 128, 42, 11, 1, false⟩,
   ⟨889, 893, 128, 42, 11, 1, false⟩, ⟨893, 897, 128, 42, 11, 1, false⟩,
   ⟨897, 901, 128, 41, 11, 1, false⟩, ⟨901, 905, 128, 41, 10, 1, false⟩,
   ⟨905, 909, 128, 41, 10, 1, false⟩, ⟨909, 913, 128, 41, 10, 1, false⟩,
   ⟨913, 917, 128, 41, 10, 1, false⟩, ⟨917, 921, 128, 41, 10, 1, false⟩,
   ⟨921, 925, 128, 41, 10, 1, false⟩, ⟨925, 929, 128, 41, 9, 1, false⟩,
   ⟨929, 933, 128, 41, 9, 1, false⟩, ⟨933, 937, 128, 41, 9, 1, false⟩,
   ⟨937, 941, 128, 41, 9, 1, false⟩, ⟨941, 945, 128, 41, 9, 1, false⟩,
   ⟨945, 949, 128, 41, 9, 1, false⟩, ⟨949, 953, 128, 41, 9, 1, false⟩,
   ⟨953, 961, 128, 41, 11, 1, false⟩, ⟨961, 969, 128, 41, 11, 1, false⟩,
   ⟨969, 977, 128, 41, 10, 1, false⟩, ⟨977, 985, 128, 41, 10, 1, false⟩,
   ⟨985, 993, 128, 41, 9, 1, false⟩, ⟨993, 1001, 128, 41, 9, 1, false⟩,
   ⟨1001, 1009, 128, 41, 9, 1, false⟩, ⟨1009, 1017, 128, 41, 9, 1, false⟩,
   ⟨1017, 1025, 128, 41, 9, 1, false⟩, ⟨1025, 1033, 128, 40, 9, 1, false⟩,
   ⟨1033, 1041, 128, 40, 8, 1, false⟩, ⟨1041, 1049, 128, 40, 8, 1, false⟩,
   ⟨1049, 1057, 128, 40, 8, 1, false⟩, ⟨1057, 1065, 128, 40, 8, 1, false⟩,
   ⟨1065, 1073, 128, 40, 8, 1, false⟩, ⟨1073, 1081, 128, 40, 7, 1, false⟩,
   ⟨1081, 1089, 128, 40, 7, 1, false⟩, ⟨1089, 1097, 128, 40, 7, 1, false⟩,
   ⟨1097, 1113, 128, 40, 11, 1, false⟩, ⟨1113, 1129, 128, 40, 9, 1, false⟩,
   ⟨1129, 1145, 128, 40, 9, 1, false⟩, ⟨1145, 1161, 128, 40, 8, 1, false⟩,
   ⟨1161, 1177, 128, 39, 8, 1, false⟩, ⟨1177, 1193, 128, 39, 7, 1, false⟩,
   ⟨1193, 1209, 128, 39, 7, 1, false⟩, ⟨1209, 1225, 128, 39, 7, 1, false⟩,
   ⟨1225, 1241, 128, 39, 7, 1, false⟩, ⟨1241, 1257, 128, 39, 7, 1, false⟩,
   ⟨1257, 1273, 128, 39, 7, 1, false⟩, ⟨1273, 1289, 128, 39, 7, 1, false⟩,
   ⟨1289, 1305, 128, 38, 7, 1, false⟩, ⟨1305, 1321, 128, 38, 6, 1, false⟩,
   ⟨1321, 1337, 128, 38, 6, 1, false⟩, ⟨1337, 1353, 128, 38, 6, 1, false⟩,
   ⟨1353, 1369, 128, 38, 6, 1, false⟩, ⟨1369, 1385, 128, 38, 6, 1, false⟩,
   ⟨1385, 1417, 128, 38, 9, 1, false⟩, ⟨1417, 1449, 128, 37, 7, 1, false⟩,
   ⟨1449, 1481, 128, 37, 7, 1, false⟩, ⟨1481, 1513, 128, 37, 7, 1, false⟩]
def pcp123_od2_s0_boxes_c4 : List OddFastBox :=
  [⟨1513, 1545, 128, 37, 6, 1, false⟩, ⟨1545, 1577, 128, 36, 6, 1, false⟩,
   ⟨1577, 1609, 128, 36, 6, 1, false⟩, ⟨1609, 1641, 128, 36, 6, 1, false⟩,
   ⟨1641, 1673, 128, 36, 5, 1, false⟩, ⟨1673, 1705, 128, 35, 5, 1, false⟩,
   ⟨1705, 1737, 128, 35, 5, 1, false⟩, ⟨1737, 1769, 128, 35, 5, 1, false⟩,
   ⟨1769, 1801, 128, 35, 5, 1, false⟩, ⟨1801, 1833, 128, 34, 5, 1, false⟩,
   ⟨1833, 1865, 128, 34, 5, 1, false⟩, ⟨1865, 1897, 128, 34, 5, 1, false⟩,
   ⟨1897, 1929, 128, 34, 5, 1, false⟩, ⟨1929, 1961, 128, 33, 5, 1, false⟩,
   ⟨1961, 2025, 128, 33, 8, 1, false⟩, ⟨2025, 2089, 128, 33, 7, 1, false⟩,
   ⟨2089, 2153, 128, 32, 6, 1, false⟩, ⟨2153, 2217, 128, 32, 6, 1, false⟩,
   ⟨2217, 2281, 128, 31, 5, 1, false⟩, ⟨2281, 2345, 128, 31, 5, 1, false⟩,
   ⟨2345, 2409, 128, 30, 7, 0, false⟩, ⟨2409, 2473, 128, 30, 6, 0, false⟩,
   ⟨2473, 2537, 128, 29, 5, 0, false⟩, ⟨2537, 2601, 128, 29, 5, 0, false⟩,
   ⟨2601, 2665, 128, 28, 5, 0, false⟩, ⟨2665, 2729, 128, 28, 5, 0, false⟩,
   ⟨2729, 2793, 128, 27, 5, 0, false⟩, ⟨2793, 2857, 128, 27, 5, 0, false⟩,
   ⟨2857, 2921, 128, 26, 5, 0, false⟩, ⟨2921, 2985, 128, 26, 5, 0, false⟩,
   ⟨2985, 3049, 128, 25, 4, 0, false⟩, ⟨3049, 3113, 128, 25, 4, 0, false⟩,
   ⟨3113, 3241, 128, 24, 7, 1, false⟩, ⟨3241, 3369, 128, 23, 7, 0, false⟩,
   ⟨3369, 3497, 128, 22, 6, 0, false⟩, ⟨3497, 3625, 128, 21, 5, 0, false⟩,
   ⟨3625, 3753, 128, 20, 5, 0, false⟩, ⟨3753, 3881, 128, 19, 5, 0, false⟩,
   ⟨3881, 4009, 128, 18, 5, 0, false⟩, ⟨4009, 4137, 128, 17, 5, 0, false⟩,
   ⟨4137, 4265, 128, 16, 5, 0, false⟩, ⟨4265, 4393, 128, 15, 5, 0, false⟩,
   ⟨4393, 4521, 128, 14, 4, 0, false⟩, ⟨4521, 4649, 128, 13, 4, 0, false⟩,
   ⟨4649, 4777, 128, 12, 4, 0, false⟩, ⟨4777, 4905, 128, 11, 4, 0, false⟩,
   ⟨4905, 5033, 128, 10, 4, 0, false⟩, ⟨5033, 5161, 128, 9, 4, 0, false⟩,
   ⟨5161, 5289, 128, 8, 4, 0, false⟩, ⟨5289, 5545, 128, 7, 6, 0, false⟩,
   ⟨5545, 5801, 128, 5, 5, 0, false⟩, ⟨11602, 11945, 256, 3, 3, 0, false⟩,
   ⟨11945, 12288, 256, 2, 2, 0, false⟩]
def pcp123_od2_s0_boxes : List OddFastBox :=
  pcp123_od2_s0_boxes_c0 ++ pcp123_od2_s0_boxes_c1 ++ pcp123_od2_s0_boxes_c2 ++
  pcp123_od2_s0_boxes_c3 ++ pcp123_od2_s0_boxes_c4
private theorem pcp123_od2_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      533 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      24 8 (pcp123_od2_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_59 <|
  hr
private theorem pcp123_od2_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      653 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      533 128 (pcp123_od2_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_119 <|
  hr
private theorem pcp123_od2_s0_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      873 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      653 128 (pcp123_od2_s0_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_179 <|
  hr
private theorem pcp123_od2_s0_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      1513 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      873 128 (pcp123_od2_s0_boxes_c3 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_188 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_189 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_190 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_191 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_192 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_193 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_194 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_195 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_196 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_197 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_198 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_199 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_200 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_201 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_202 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_203 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_204 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_205 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_206 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_207 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_208 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_209 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_210 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_211 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_212 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_213 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_214 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_215 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_216 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_217 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_218 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_219 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_220 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_221 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_222 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_223 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_224 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_225 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_226 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_227 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_228 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_229 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_230 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_231 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_232 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_233 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_234 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_235 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_236 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_237 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_238 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_239 <|
  hr
private theorem pcp123_od2_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      1513 128 pcp123_od2_s0_boxes_c4 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_240 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_241 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_242 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_243 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_244 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_245 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_246 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_247 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_248 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_249 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_250 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_251 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_252 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_253 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_254 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_255 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_256 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_257 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_258 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_259 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_260 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_261 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_262 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_263 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_264 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_265 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_266 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_267 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_268 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_269 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_270 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_271 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_272 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_273 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_274 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_275 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_276 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_277 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_278 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_279 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_280 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_281 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_282 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_283 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_284 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_285 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_286 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_287 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_288 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_289 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_290 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_291 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od2_s0_292 <|
  checkOddSegFast_nil (by decide)
theorem pcp123_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 2 48 1 12288 256
      24 8 pcp123_od2_s0_boxes = true :=
  pcp123_od2_s0_ok_s0 <|
  pcp123_od2_s0_ok_s1 <|
  pcp123_od2_s0_ok_s2 <|
  pcp123_od2_s0_ok_s3 <|
  pcp123_od2_s0_ok_last

theorem pcp123_od2_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 2
        24 8 12288 256) :=
  pcp123_oddSeg 2 24 8 (by decide) 12288 256 (by decide)
    pcp123_od2_s0_boxes rfl pcp123_od2_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
