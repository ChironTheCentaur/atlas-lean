/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01bCore

/-!
# Mixed Odd Chunk 2 for `[0.517875,0.51805]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6sl_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01b_od2_0 :
    b6sl_01b_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_1 :
    b6sl_01b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_2 :
    b6sl_01b_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_3 :
    b6sl_01b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_4 :
    b6sl_01b_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_5 :
    b6sl_01b_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_6 :
    b6sl_01b_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_7 :
    b6sl_01b_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_8 :
    b6sl_01b_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_9 :
    b6sl_01b_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_10 :
    b6sl_01b_odBoxOk 2
      ⟨115, 116, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_11 :
    b6sl_01b_odBoxOk 2
      ⟨232, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_12 :
    b6sl_01b_odBoxOk 2
      ⟨233, 234, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_13 :
    b6sl_01b_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_14 :
    b6sl_01b_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_15 :
    b6sl_01b_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_16 :
    b6sl_01b_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_17 :
    b6sl_01b_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_18 :
    b6sl_01b_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_19 :
    b6sl_01b_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_20 :
    b6sl_01b_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_21 :
    b6sl_01b_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_22 :
    b6sl_01b_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_23 :
    b6sl_01b_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_24 :
    b6sl_01b_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_25 :
    b6sl_01b_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_26 :
    b6sl_01b_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_27 :
    b6sl_01b_odBoxOk 2
      ⟨248, 249, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_28 :
    b6sl_01b_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_29 :
    b6sl_01b_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_30 :
    b6sl_01b_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_31 :
    b6sl_01b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_32 :
    b6sl_01b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_33 :
    b6sl_01b_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_34 :
    b6sl_01b_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_35 :
    b6sl_01b_odBoxOk 2
      ⟨506, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_36 :
    b6sl_01b_odBoxOk 2
      ⟨507, 508, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_37 :
    b6sl_01b_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_38 :
    b6sl_01b_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_39 :
    b6sl_01b_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_40 :
    b6sl_01b_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_41 :
    b6sl_01b_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_42 :
    b6sl_01b_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_43 :
    b6sl_01b_odBoxOk 2
      ⟨514, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_44 :
    b6sl_01b_odBoxOk 2
      ⟨515, 516, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_45 :
    b6sl_01b_odBoxOk 2
      ⟨516, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_46 :
    b6sl_01b_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_47 :
    b6sl_01b_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_48 :
    b6sl_01b_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_49 :
    b6sl_01b_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_50 :
    b6sl_01b_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_51 :
    b6sl_01b_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_52 :
    b6sl_01b_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_53 :
    b6sl_01b_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_54 :
    b6sl_01b_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_55 :
    b6sl_01b_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_56 :
    b6sl_01b_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_57 :
    b6sl_01b_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_58 :
    b6sl_01b_odBoxOk 2
      ⟨531, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_59 :
    b6sl_01b_odBoxOk 2
      ⟨533, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_60 :
    b6sl_01b_odBoxOk 2
      ⟨535, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_61 :
    b6sl_01b_odBoxOk 2
      ⟨537, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_62 :
    b6sl_01b_odBoxOk 2
      ⟨539, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_63 :
    b6sl_01b_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_64 :
    b6sl_01b_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_65 :
    b6sl_01b_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_66 :
    b6sl_01b_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_67 :
    b6sl_01b_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_68 :
    b6sl_01b_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_69 :
    b6sl_01b_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_70 :
    b6sl_01b_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_71 :
    b6sl_01b_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_72 :
    b6sl_01b_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_73 :
    b6sl_01b_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_74 :
    b6sl_01b_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_75 :
    b6sl_01b_odBoxOk 2
      ⟨565, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_76 :
    b6sl_01b_odBoxOk 2
      ⟨567, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_77 :
    b6sl_01b_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_78 :
    b6sl_01b_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_79 :
    b6sl_01b_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_80 :
    b6sl_01b_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_81 :
    b6sl_01b_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_82 :
    b6sl_01b_odBoxOk 2
      ⟨579, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_83 :
    b6sl_01b_odBoxOk 2
      ⟨581, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_84 :
    b6sl_01b_odBoxOk 2
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_85 :
    b6sl_01b_odBoxOk 2
      ⟨585, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_86 :
    b6sl_01b_odBoxOk 2
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_87 :
    b6sl_01b_odBoxOk 2
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_88 :
    b6sl_01b_odBoxOk 2
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_89 :
    b6sl_01b_odBoxOk 2
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_90 :
    b6sl_01b_odBoxOk 2
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_91 :
    b6sl_01b_odBoxOk 2
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_92 :
    b6sl_01b_odBoxOk 2
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_93 :
    b6sl_01b_odBoxOk 2
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_94 :
    b6sl_01b_odBoxOk 2
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_95 :
    b6sl_01b_odBoxOk 2
      ⟨605, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_96 :
    b6sl_01b_odBoxOk 2
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_97 :
    b6sl_01b_odBoxOk 2
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_98 :
    b6sl_01b_odBoxOk 2
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_99 :
    b6sl_01b_odBoxOk 2
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_100 :
    b6sl_01b_odBoxOk 2
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_101 :
    b6sl_01b_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_102 :
    b6sl_01b_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_103 :
    b6sl_01b_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_104 :
    b6sl_01b_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_105 :
    b6sl_01b_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_106 :
    b6sl_01b_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_107 :
    b6sl_01b_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_108 :
    b6sl_01b_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_109 :
    b6sl_01b_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_110 :
    b6sl_01b_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_111 :
    b6sl_01b_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_112 :
    b6sl_01b_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_113 :
    b6sl_01b_odBoxOk 2
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_114 :
    b6sl_01b_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_115 :
    b6sl_01b_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_116 :
    b6sl_01b_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_117 :
    b6sl_01b_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_118 :
    b6sl_01b_odBoxOk 2
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_119 :
    b6sl_01b_odBoxOk 2
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_120 :
    b6sl_01b_odBoxOk 2
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_121 :
    b6sl_01b_odBoxOk 2
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_122 :
    b6sl_01b_odBoxOk 2
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_123 :
    b6sl_01b_odBoxOk 2
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_124 :
    b6sl_01b_odBoxOk 2
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_125 :
    b6sl_01b_odBoxOk 2
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_126 :
    b6sl_01b_odBoxOk 2
      ⟨667, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_127 :
    b6sl_01b_odBoxOk 2
      ⟨669, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_128 :
    b6sl_01b_odBoxOk 2
      ⟨671, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_129 :
    b6sl_01b_odBoxOk 2
      ⟨673, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_130 :
    b6sl_01b_odBoxOk 2
      ⟨675, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_131 :
    b6sl_01b_odBoxOk 2
      ⟨677, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_132 :
    b6sl_01b_odBoxOk 2
      ⟨679, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_133 :
    b6sl_01b_odBoxOk 2
      ⟨681, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_134 :
    b6sl_01b_odBoxOk 2
      ⟨683, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_135 :
    b6sl_01b_odBoxOk 2
      ⟨685, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_136 :
    b6sl_01b_odBoxOk 2
      ⟨687, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_137 :
    b6sl_01b_odBoxOk 2
      ⟨691, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_138 :
    b6sl_01b_odBoxOk 2
      ⟨695, 699, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_139 :
    b6sl_01b_odBoxOk 2
      ⟨699, 703, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_140 :
    b6sl_01b_odBoxOk 2
      ⟨703, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_141 :
    b6sl_01b_odBoxOk 2
      ⟨707, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_142 :
    b6sl_01b_odBoxOk 2
      ⟨711, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_143 :
    b6sl_01b_odBoxOk 2
      ⟨715, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_144 :
    b6sl_01b_odBoxOk 2
      ⟨719, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_145 :
    b6sl_01b_odBoxOk 2
      ⟨723, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_146 :
    b6sl_01b_odBoxOk 2
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_147 :
    b6sl_01b_odBoxOk 2
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_148 :
    b6sl_01b_odBoxOk 2
      ⟨735, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_149 :
    b6sl_01b_odBoxOk 2
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_150 :
    b6sl_01b_odBoxOk 2
      ⟨743, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_151 :
    b6sl_01b_odBoxOk 2
      ⟨747, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_152 :
    b6sl_01b_odBoxOk 2
      ⟨751, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_153 :
    b6sl_01b_odBoxOk 2
      ⟨755, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_154 :
    b6sl_01b_odBoxOk 2
      ⟨759, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_155 :
    b6sl_01b_odBoxOk 2
      ⟨763, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_156 :
    b6sl_01b_odBoxOk 2
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_157 :
    b6sl_01b_odBoxOk 2
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_158 :
    b6sl_01b_odBoxOk 2
      ⟨775, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_159 :
    b6sl_01b_odBoxOk 2
      ⟨779, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_160 :
    b6sl_01b_odBoxOk 2
      ⟨783, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_161 :
    b6sl_01b_odBoxOk 2
      ⟨787, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_162 :
    b6sl_01b_odBoxOk 2
      ⟨791, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_163 :
    b6sl_01b_odBoxOk 2
      ⟨795, 799, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_164 :
    b6sl_01b_odBoxOk 2
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_165 :
    b6sl_01b_odBoxOk 2
      ⟨803, 807, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_166 :
    b6sl_01b_odBoxOk 2
      ⟨807, 811, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_167 :
    b6sl_01b_odBoxOk 2
      ⟨811, 815, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_168 :
    b6sl_01b_odBoxOk 2
      ⟨815, 819, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_169 :
    b6sl_01b_odBoxOk 2
      ⟨819, 823, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_170 :
    b6sl_01b_odBoxOk 2
      ⟨823, 827, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_171 :
    b6sl_01b_odBoxOk 2
      ⟨827, 831, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_172 :
    b6sl_01b_odBoxOk 2
      ⟨831, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_173 :
    b6sl_01b_odBoxOk 2
      ⟨833, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_174 :
    b6sl_01b_odBoxOk 2
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_175 :
    b6sl_01b_odBoxOk 2
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_176 :
    b6sl_01b_odBoxOk 2
      ⟨839, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_177 :
    b6sl_01b_odBoxOk 2
      ⟨841, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_178 :
    b6sl_01b_odBoxOk 2
      ⟨843, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_179 :
    b6sl_01b_odBoxOk 2
      ⟨845, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_180 :
    b6sl_01b_odBoxOk 2
      ⟨847, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_181 :
    b6sl_01b_odBoxOk 2
      ⟨849, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_182 :
    b6sl_01b_odBoxOk 2
      ⟨851, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_183 :
    b6sl_01b_odBoxOk 2
      ⟨853, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_184 :
    b6sl_01b_odBoxOk 2
      ⟨855, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_185 :
    b6sl_01b_odBoxOk 2
      ⟨857, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_186 :
    b6sl_01b_odBoxOk 2
      ⟨859, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_187 :
    b6sl_01b_odBoxOk 2
      ⟨861, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_188 :
    b6sl_01b_odBoxOk 2
      ⟨863, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_189 :
    b6sl_01b_odBoxOk 2
      ⟨865, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_190 :
    b6sl_01b_odBoxOk 2
      ⟨867, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_191 :
    b6sl_01b_odBoxOk 2
      ⟨869, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_192 :
    b6sl_01b_odBoxOk 2
      ⟨871, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_193 :
    b6sl_01b_odBoxOk 2
      ⟨873, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_194 :
    b6sl_01b_odBoxOk 2
      ⟨875, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_195 :
    b6sl_01b_odBoxOk 2
      ⟨877, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_196 :
    b6sl_01b_odBoxOk 2
      ⟨879, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_197 :
    b6sl_01b_odBoxOk 2
      ⟨881, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_198 :
    b6sl_01b_odBoxOk 2
      ⟨883, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_199 :
    b6sl_01b_odBoxOk 2
      ⟨885, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_200 :
    b6sl_01b_odBoxOk 2
      ⟨887, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_201 :
    b6sl_01b_odBoxOk 2
      ⟨889, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_202 :
    b6sl_01b_odBoxOk 2
      ⟨891, 893, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_203 :
    b6sl_01b_odBoxOk 2
      ⟨893, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_204 :
    b6sl_01b_odBoxOk 2
      ⟨895, 899, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_205 :
    b6sl_01b_odBoxOk 2
      ⟨899, 903, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_206 :
    b6sl_01b_odBoxOk 2
      ⟨903, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_207 :
    b6sl_01b_odBoxOk 2
      ⟨907, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_208 :
    b6sl_01b_odBoxOk 2
      ⟨911, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_209 :
    b6sl_01b_odBoxOk 2
      ⟨915, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_210 :
    b6sl_01b_odBoxOk 2
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_211 :
    b6sl_01b_odBoxOk 2
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_212 :
    b6sl_01b_odBoxOk 2
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_213 :
    b6sl_01b_odBoxOk 2
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_214 :
    b6sl_01b_odBoxOk 2
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_215 :
    b6sl_01b_odBoxOk 2
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_216 :
    b6sl_01b_odBoxOk 2
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_217 :
    b6sl_01b_odBoxOk 2
      ⟨947, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_218 :
    b6sl_01b_odBoxOk 2
      ⟨951, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_219 :
    b6sl_01b_odBoxOk 2
      ⟨955, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_220 :
    b6sl_01b_odBoxOk 2
      ⟨959, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_221 :
    b6sl_01b_odBoxOk 2
      ⟨963, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_222 :
    b6sl_01b_odBoxOk 2
      ⟨967, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_223 :
    b6sl_01b_odBoxOk 2
      ⟨971, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_224 :
    b6sl_01b_odBoxOk 2
      ⟨975, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_225 :
    b6sl_01b_odBoxOk 2
      ⟨983, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_226 :
    b6sl_01b_odBoxOk 2
      ⟨991, 999, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_227 :
    b6sl_01b_odBoxOk 2
      ⟨999, 1007, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_228 :
    b6sl_01b_odBoxOk 2
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_229 :
    b6sl_01b_odBoxOk 2
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_230 :
    b6sl_01b_odBoxOk 2
      ⟨1023, 1031, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_231 :
    b6sl_01b_odBoxOk 2
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_232 :
    b6sl_01b_odBoxOk 2
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_233 :
    b6sl_01b_odBoxOk 2
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_234 :
    b6sl_01b_odBoxOk 2
      ⟨1055, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_235 :
    b6sl_01b_odBoxOk 2
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_236 :
    b6sl_01b_odBoxOk 2
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_237 :
    b6sl_01b_odBoxOk 2
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_238 :
    b6sl_01b_odBoxOk 2
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_239 :
    b6sl_01b_odBoxOk 2
      ⟨1095, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_240 :
    b6sl_01b_odBoxOk 2
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_241 :
    b6sl_01b_odBoxOk 2
      ⟨1111, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_242 :
    b6sl_01b_odBoxOk 2
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_243 :
    b6sl_01b_odBoxOk 2
      ⟨1143, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_244 :
    b6sl_01b_odBoxOk 2
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_245 :
    b6sl_01b_odBoxOk 2
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_246 :
    b6sl_01b_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_247 :
    b6sl_01b_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_248 :
    b6sl_01b_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_249 :
    b6sl_01b_odBoxOk 2
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_250 :
    b6sl_01b_odBoxOk 2
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_251 :
    b6sl_01b_odBoxOk 2
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_252 :
    b6sl_01b_odBoxOk 2
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_253 :
    b6sl_01b_odBoxOk 2
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_254 :
    b6sl_01b_odBoxOk 2
      ⟨1319, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_255 :
    b6sl_01b_odBoxOk 2
      ⟨1335, 1351, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_256 :
    b6sl_01b_odBoxOk 2
      ⟨1351, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_257 :
    b6sl_01b_odBoxOk 2
      ⟨1367, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_258 :
    b6sl_01b_odBoxOk 2
      ⟨1399, 1431, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_259 :
    b6sl_01b_odBoxOk 2
      ⟨1431, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_260 :
    b6sl_01b_odBoxOk 2
      ⟨1463, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_261 :
    b6sl_01b_odBoxOk 2
      ⟨1495, 1527, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_262 :
    b6sl_01b_odBoxOk 2
      ⟨1527, 1559, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_263 :
    b6sl_01b_odBoxOk 2
      ⟨1559, 1591, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_264 :
    b6sl_01b_odBoxOk 2
      ⟨1591, 1623, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_265 :
    b6sl_01b_odBoxOk 2
      ⟨1623, 1655, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_266 :
    b6sl_01b_odBoxOk 2
      ⟨1655, 1687, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_267 :
    b6sl_01b_odBoxOk 2
      ⟨1687, 1719, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_268 :
    b6sl_01b_odBoxOk 2
      ⟨1719, 1751, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_269 :
    b6sl_01b_odBoxOk 2
      ⟨1751, 1783, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_270 :
    b6sl_01b_odBoxOk 2
      ⟨1783, 1815, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_271 :
    b6sl_01b_odBoxOk 2
      ⟨1815, 1847, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_272 :
    b6sl_01b_odBoxOk 2
      ⟨1847, 1879, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_273 :
    b6sl_01b_odBoxOk 2
      ⟨1879, 1943, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_274 :
    b6sl_01b_odBoxOk 2
      ⟨1943, 2007, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_275 :
    b6sl_01b_odBoxOk 2
      ⟨2007, 2071, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_276 :
    b6sl_01b_odBoxOk 2
      ⟨2071, 2135, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_277 :
    b6sl_01b_odBoxOk 2
      ⟨2135, 2199, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_278 :
    b6sl_01b_odBoxOk 2
      ⟨2199, 2263, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_279 :
    b6sl_01b_odBoxOk 2
      ⟨2263, 2327, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_280 :
    b6sl_01b_odBoxOk 2
      ⟨2327, 2391, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_281 :
    b6sl_01b_odBoxOk 2
      ⟨2391, 2455, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_282 :
    b6sl_01b_odBoxOk 2
      ⟨2455, 2519, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_283 :
    b6sl_01b_odBoxOk 2
      ⟨2519, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_284 :
    b6sl_01b_odBoxOk 2
      ⟨2583, 2647, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_285 :
    b6sl_01b_odBoxOk 2
      ⟨2647, 2711, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_286 :
    b6sl_01b_odBoxOk 2
      ⟨2711, 2775, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_287 :
    b6sl_01b_odBoxOk 2
      ⟨2775, 2839, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_288 :
    b6sl_01b_odBoxOk 2
      ⟨2839, 2903, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_289 :
    b6sl_01b_odBoxOk 2
      ⟨2903, 3031, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_290 :
    b6sl_01b_odBoxOk 2
      ⟨3031, 3159, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_291 :
    b6sl_01b_odBoxOk 2
      ⟨3159, 3287, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_292 :
    b6sl_01b_odBoxOk 2
      ⟨3287, 3415, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_293 :
    b6sl_01b_odBoxOk 2
      ⟨3415, 3543, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_294 :
    b6sl_01b_odBoxOk 2
      ⟨3543, 3671, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_295 :
    b6sl_01b_odBoxOk 2
      ⟨3671, 3799, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_296 :
    b6sl_01b_odBoxOk 2
      ⟨3799, 3927, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_297 :
    b6sl_01b_odBoxOk 2
      ⟨3927, 4055, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_298 :
    b6sl_01b_odBoxOk 2
      ⟨4055, 4183, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_299 :
    b6sl_01b_odBoxOk 2
      ⟨4183, 4311, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_300 :
    b6sl_01b_odBoxOk 2
      ⟨4311, 4439, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_301 :
    b6sl_01b_odBoxOk 2
      ⟨4439, 4567, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_302 :
    b6sl_01b_odBoxOk 2
      ⟨4567, 4695, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_303 :
    b6sl_01b_odBoxOk 2
      ⟨4695, 4823, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_304 :
    b6sl_01b_odBoxOk 2
      ⟨4823, 5079, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_305 :
    b6sl_01b_odBoxOk 2
      ⟨5079, 5335, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_306 :
    b6sl_01b_odBoxOk 2
      ⟨5335, 5591, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_307 :
    b6sl_01b_odBoxOk 2
      ⟨5591, 5847, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_308 :
    b6sl_01b_odBoxOk 2
      ⟨5847, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      535 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      3 1 (b6sl_01b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_59 <|
  hr
private theorem b6sl_01b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      655 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      535 128 (b6sl_01b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_119 <|
  hr
private theorem b6sl_01b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      847 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      655 128 (b6sl_01b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_179 <|
  hr
private theorem b6sl_01b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      1103 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      847 128 (b6sl_01b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_239 <|
  hr
private theorem b6sl_01b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      4311 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      1103 128 (b6sl_01b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_299 <|
  hr
private theorem b6sl_01b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      4311 128 b6sl_01b_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01b_od2_308 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_01b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01b_pPos b6sl_01b_pNeg b6sl_01b_pPosCol b6sl_01b_pNegCol
      20715 20722 55870 55880 40000 2
      48 1
      3 1 b6sl_01b_od2_boxes = true :=
  b6sl_01b_od2_ok_s0 <|
  b6sl_01b_od2_ok_s1 <|
  b6sl_01b_od2_ok_s2 <|
  b6sl_01b_od2_ok_s3 <|
  b6sl_01b_od2_ok_s4 <|
  b6sl_01b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
