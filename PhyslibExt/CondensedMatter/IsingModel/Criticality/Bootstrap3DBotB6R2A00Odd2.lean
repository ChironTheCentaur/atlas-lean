/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A00Core

/-!
# Mixed Odd Chunk 2 for `[0.517,0.51735]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r2a_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_00_od2_0 :
    b6r2a_00_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_1 :
    b6r2a_00_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_2 :
    b6r2a_00_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_3 :
    b6r2a_00_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_4 :
    b6r2a_00_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_5 :
    b6r2a_00_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_6 :
    b6r2a_00_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_7 :
    b6r2a_00_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_8 :
    b6r2a_00_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_9 :
    b6r2a_00_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_10 :
    b6r2a_00_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_11 :
    b6r2a_00_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_12 :
    b6r2a_00_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_13 :
    b6r2a_00_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_14 :
    b6r2a_00_odBoxOk 2
      ⟨119, 120, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_15 :
    b6r2a_00_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_16 :
    b6r2a_00_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_17 :
    b6r2a_00_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_18 :
    b6r2a_00_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_19 :
    b6r2a_00_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_20 :
    b6r2a_00_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_21 :
    b6r2a_00_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_22 :
    b6r2a_00_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_23 :
    b6r2a_00_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_24 :
    b6r2a_00_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_25 :
    b6r2a_00_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_26 :
    b6r2a_00_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_27 :
    b6r2a_00_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_28 :
    b6r2a_00_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_29 :
    b6r2a_00_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_30 :
    b6r2a_00_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_31 :
    b6r2a_00_odBoxOk 2
      ⟨256, 257, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_32 :
    b6r2a_00_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_33 :
    b6r2a_00_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_34 :
    b6r2a_00_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_35 :
    b6r2a_00_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_36 :
    b6r2a_00_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_37 :
    b6r2a_00_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_38 :
    b6r2a_00_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_39 :
    b6r2a_00_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_40 :
    b6r2a_00_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_41 :
    b6r2a_00_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_42 :
    b6r2a_00_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_43 :
    b6r2a_00_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_44 :
    b6r2a_00_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_45 :
    b6r2a_00_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_46 :
    b6r2a_00_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_47 :
    b6r2a_00_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_48 :
    b6r2a_00_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_49 :
    b6r2a_00_odBoxOk 2
      ⟨531, 532, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_50 :
    b6r2a_00_odBoxOk 2
      ⟨532, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_51 :
    b6r2a_00_odBoxOk 2
      ⟨533, 534, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_52 :
    b6r2a_00_odBoxOk 2
      ⟨534, 535, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_53 :
    b6r2a_00_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_54 :
    b6r2a_00_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_55 :
    b6r2a_00_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_56 :
    b6r2a_00_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_57 :
    b6r2a_00_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_58 :
    b6r2a_00_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_59 :
    b6r2a_00_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_60 :
    b6r2a_00_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_61 :
    b6r2a_00_odBoxOk 2
      ⟨543, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_62 :
    b6r2a_00_odBoxOk 2
      ⟨545, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_63 :
    b6r2a_00_odBoxOk 2
      ⟨547, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_64 :
    b6r2a_00_odBoxOk 2
      ⟨549, 551, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_65 :
    b6r2a_00_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_66 :
    b6r2a_00_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_67 :
    b6r2a_00_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_68 :
    b6r2a_00_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_69 :
    b6r2a_00_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_70 :
    b6r2a_00_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_71 :
    b6r2a_00_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_72 :
    b6r2a_00_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_73 :
    b6r2a_00_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_74 :
    b6r2a_00_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_75 :
    b6r2a_00_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_76 :
    b6r2a_00_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_77 :
    b6r2a_00_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_78 :
    b6r2a_00_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_79 :
    b6r2a_00_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_80 :
    b6r2a_00_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_81 :
    b6r2a_00_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_82 :
    b6r2a_00_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_83 :
    b6r2a_00_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_84 :
    b6r2a_00_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_85 :
    b6r2a_00_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_86 :
    b6r2a_00_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_87 :
    b6r2a_00_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_88 :
    b6r2a_00_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_89 :
    b6r2a_00_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_90 :
    b6r2a_00_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_91 :
    b6r2a_00_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_92 :
    b6r2a_00_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_93 :
    b6r2a_00_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_94 :
    b6r2a_00_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_95 :
    b6r2a_00_odBoxOk 2
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_96 :
    b6r2a_00_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_97 :
    b6r2a_00_odBoxOk 2
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_98 :
    b6r2a_00_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_99 :
    b6r2a_00_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_100 :
    b6r2a_00_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_101 :
    b6r2a_00_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_102 :
    b6r2a_00_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_103 :
    b6r2a_00_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_104 :
    b6r2a_00_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_105 :
    b6r2a_00_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_106 :
    b6r2a_00_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_107 :
    b6r2a_00_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_108 :
    b6r2a_00_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_109 :
    b6r2a_00_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_110 :
    b6r2a_00_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_111 :
    b6r2a_00_odBoxOk 2
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_112 :
    b6r2a_00_odBoxOk 2
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_113 :
    b6r2a_00_odBoxOk 2
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_114 :
    b6r2a_00_odBoxOk 2
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_115 :
    b6r2a_00_odBoxOk 2
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_116 :
    b6r2a_00_odBoxOk 2
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_117 :
    b6r2a_00_odBoxOk 2
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_118 :
    b6r2a_00_odBoxOk 2
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_119 :
    b6r2a_00_odBoxOk 2
      ⟨659, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_120 :
    b6r2a_00_odBoxOk 2
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_121 :
    b6r2a_00_odBoxOk 2
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_122 :
    b6r2a_00_odBoxOk 2
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_123 :
    b6r2a_00_odBoxOk 2
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_124 :
    b6r2a_00_odBoxOk 2
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_125 :
    b6r2a_00_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_126 :
    b6r2a_00_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_127 :
    b6r2a_00_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_128 :
    b6r2a_00_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_129 :
    b6r2a_00_odBoxOk 2
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_130 :
    b6r2a_00_odBoxOk 2
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_131 :
    b6r2a_00_odBoxOk 2
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_132 :
    b6r2a_00_odBoxOk 2
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_133 :
    b6r2a_00_odBoxOk 2
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_134 :
    b6r2a_00_odBoxOk 2
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_135 :
    b6r2a_00_odBoxOk 2
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_136 :
    b6r2a_00_odBoxOk 2
      ⟨693, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_137 :
    b6r2a_00_odBoxOk 2
      ⟨695, 697, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_138 :
    b6r2a_00_odBoxOk 2
      ⟨697, 699, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_139 :
    b6r2a_00_odBoxOk 2
      ⟨699, 701, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_140 :
    b6r2a_00_odBoxOk 2
      ⟨701, 703, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_141 :
    b6r2a_00_odBoxOk 2
      ⟨703, 705, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_142 :
    b6r2a_00_odBoxOk 2
      ⟨705, 707, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_143 :
    b6r2a_00_odBoxOk 2
      ⟨707, 709, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_144 :
    b6r2a_00_odBoxOk 2
      ⟨709, 711, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_145 :
    b6r2a_00_odBoxOk 2
      ⟨711, 713, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_146 :
    b6r2a_00_odBoxOk 2
      ⟨713, 715, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_147 :
    b6r2a_00_odBoxOk 2
      ⟨715, 717, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_148 :
    b6r2a_00_odBoxOk 2
      ⟨717, 719, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_149 :
    b6r2a_00_odBoxOk 2
      ⟨719, 721, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_150 :
    b6r2a_00_odBoxOk 2
      ⟨721, 723, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_151 :
    b6r2a_00_odBoxOk 2
      ⟨723, 724, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_152 :
    b6r2a_00_odBoxOk 2
      ⟨724, 725, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_153 :
    b6r2a_00_odBoxOk 2
      ⟨725, 726, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_154 :
    b6r2a_00_odBoxOk 2
      ⟨726, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_155 :
    b6r2a_00_odBoxOk 2
      ⟨727, 728, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_156 :
    b6r2a_00_odBoxOk 2
      ⟨728, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_157 :
    b6r2a_00_odBoxOk 2
      ⟨729, 730, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_158 :
    b6r2a_00_odBoxOk 2
      ⟨730, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_159 :
    b6r2a_00_odBoxOk 2
      ⟨731, 732, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_160 :
    b6r2a_00_odBoxOk 2
      ⟨732, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_161 :
    b6r2a_00_odBoxOk 2
      ⟨733, 734, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_162 :
    b6r2a_00_odBoxOk 2
      ⟨734, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_163 :
    b6r2a_00_odBoxOk 2
      ⟨735, 736, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_164 :
    b6r2a_00_odBoxOk 2
      ⟨736, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_165 :
    b6r2a_00_odBoxOk 2
      ⟨737, 738, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_166 :
    b6r2a_00_odBoxOk 2
      ⟨738, 739, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_167 :
    b6r2a_00_odBoxOk 2
      ⟨739, 740, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_168 :
    b6r2a_00_odBoxOk 2
      ⟨740, 741, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_169 :
    b6r2a_00_odBoxOk 2
      ⟨741, 742, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_170 :
    b6r2a_00_odBoxOk 2
      ⟨742, 743, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_171 :
    b6r2a_00_odBoxOk 2
      ⟨743, 744, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_172 :
    b6r2a_00_odBoxOk 2
      ⟨744, 745, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_173 :
    b6r2a_00_odBoxOk 2
      ⟨745, 746, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_174 :
    b6r2a_00_odBoxOk 2
      ⟨746, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_175 :
    b6r2a_00_odBoxOk 2
      ⟨747, 748, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_176 :
    b6r2a_00_odBoxOk 2
      ⟨748, 749, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_177 :
    b6r2a_00_odBoxOk 2
      ⟨749, 750, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_178 :
    b6r2a_00_odBoxOk 2
      ⟨750, 751, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_179 :
    b6r2a_00_odBoxOk 2
      ⟨751, 752, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_180 :
    b6r2a_00_odBoxOk 2
      ⟨752, 753, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_181 :
    b6r2a_00_odBoxOk 2
      ⟨753, 754, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_182 :
    b6r2a_00_odBoxOk 2
      ⟨754, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_183 :
    b6r2a_00_odBoxOk 2
      ⟨755, 756, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_184 :
    b6r2a_00_odBoxOk 2
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_185 :
    b6r2a_00_odBoxOk 2
      ⟨757, 758, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_186 :
    b6r2a_00_odBoxOk 2
      ⟨758, 759, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_187 :
    b6r2a_00_odBoxOk 2
      ⟨759, 760, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_188 :
    b6r2a_00_odBoxOk 2
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_189 :
    b6r2a_00_odBoxOk 2
      ⟨761, 762, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_190 :
    b6r2a_00_odBoxOk 2
      ⟨381, 382, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_191 :
    b6r2a_00_odBoxOk 2
      ⟨382, 383, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_192 :
    b6r2a_00_odBoxOk 2
      ⟨383, 384, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_193 :
    b6r2a_00_odBoxOk 2
      ⟨384, 385, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_194 :
    b6r2a_00_odBoxOk 2
      ⟨385, 386, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_195 :
    b6r2a_00_odBoxOk 2
      ⟨386, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_196 :
    b6r2a_00_odBoxOk 2
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_197 :
    b6r2a_00_odBoxOk 2
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_198 :
    b6r2a_00_odBoxOk 2
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_199 :
    b6r2a_00_odBoxOk 2
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_200 :
    b6r2a_00_odBoxOk 2
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_201 :
    b6r2a_00_odBoxOk 2
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_202 :
    b6r2a_00_odBoxOk 2
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_203 :
    b6r2a_00_odBoxOk 2
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_204 :
    b6r2a_00_odBoxOk 2
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_205 :
    b6r2a_00_odBoxOk 2
      ⟨396, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_206 :
    b6r2a_00_odBoxOk 2
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_207 :
    b6r2a_00_odBoxOk 2
      ⟨398, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_208 :
    b6r2a_00_odBoxOk 2
      ⟨399, 400, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_209 :
    b6r2a_00_odBoxOk 2
      ⟨400, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_210 :
    b6r2a_00_odBoxOk 2
      ⟨401, 402, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_211 :
    b6r2a_00_odBoxOk 2
      ⟨402, 403, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_212 :
    b6r2a_00_odBoxOk 2
      ⟨403, 404, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_213 :
    b6r2a_00_odBoxOk 2
      ⟨404, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_214 :
    b6r2a_00_odBoxOk 2
      ⟨405, 406, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_215 :
    b6r2a_00_odBoxOk 2
      ⟨406, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_216 :
    b6r2a_00_odBoxOk 2
      ⟨407, 408, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_217 :
    b6r2a_00_odBoxOk 2
      ⟨204, 205, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_218 :
    b6r2a_00_odBoxOk 2
      ⟨205, 206, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_219 :
    b6r2a_00_odBoxOk 2
      ⟨206, 207, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_220 :
    b6r2a_00_odBoxOk 2
      ⟨207, 208, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_221 :
    b6r2a_00_odBoxOk 2
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_222 :
    b6r2a_00_odBoxOk 2
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_223 :
    b6r2a_00_odBoxOk 2
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_224 :
    b6r2a_00_odBoxOk 2
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_225 :
    b6r2a_00_odBoxOk 2
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_226 :
    b6r2a_00_odBoxOk 2
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_227 :
    b6r2a_00_odBoxOk 2
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_228 :
    b6r2a_00_odBoxOk 2
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_229 :
    b6r2a_00_odBoxOk 2
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_230 :
    b6r2a_00_odBoxOk 2
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_231 :
    b6r2a_00_odBoxOk 2
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_232 :
    b6r2a_00_odBoxOk 2
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_233 :
    b6r2a_00_odBoxOk 2
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_234 :
    b6r2a_00_odBoxOk 2
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_235 :
    b6r2a_00_odBoxOk 2
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_236 :
    b6r2a_00_odBoxOk 2
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_237 :
    b6r2a_00_odBoxOk 2
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_238 :
    b6r2a_00_odBoxOk 2
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_239 :
    b6r2a_00_odBoxOk 2
      ⟨113, 114, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_240 :
    b6r2a_00_odBoxOk 2
      ⟨114, 115, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_241 :
    b6r2a_00_odBoxOk 2
      ⟨115, 116, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_242 :
    b6r2a_00_odBoxOk 2
      ⟨116, 117, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_243 :
    b6r2a_00_odBoxOk 2
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_244 :
    b6r2a_00_odBoxOk 2
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_245 :
    b6r2a_00_odBoxOk 2
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_246 :
    b6r2a_00_odBoxOk 2
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_247 :
    b6r2a_00_odBoxOk 2
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_248 :
    b6r2a_00_odBoxOk 2
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_249 :
    b6r2a_00_odBoxOk 2
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_250 :
    b6r2a_00_odBoxOk 2
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_251 :
    b6r2a_00_odBoxOk 2
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_252 :
    b6r2a_00_odBoxOk 2
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_253 :
    b6r2a_00_odBoxOk 2
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_254 :
    b6r2a_00_odBoxOk 2
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_255 :
    b6r2a_00_odBoxOk 2
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_256 :
    b6r2a_00_odBoxOk 2
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_257 :
    b6r2a_00_odBoxOk 2
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_258 :
    b6r2a_00_odBoxOk 2
      ⟨66, 67, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_259 :
    b6r2a_00_odBoxOk 2
      ⟨67, 68, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_260 :
    b6r2a_00_odBoxOk 2
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_261 :
    b6r2a_00_odBoxOk 2
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_262 :
    b6r2a_00_odBoxOk 2
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_263 :
    b6r2a_00_odBoxOk 2
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_264 :
    b6r2a_00_odBoxOk 2
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_265 :
    b6r2a_00_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_266 :
    b6r2a_00_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_267 :
    b6r2a_00_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_268 :
    b6r2a_00_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_269 :
    b6r2a_00_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_270 :
    b6r2a_00_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_271 :
    b6r2a_00_odBoxOk 2
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_272 :
    b6r2a_00_odBoxOk 2
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_273 :
    b6r2a_00_odBoxOk 2
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_274 :
    b6r2a_00_odBoxOk 2
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_275 :
    b6r2a_00_odBoxOk 2
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_276 :
    b6r2a_00_odBoxOk 2
      ⟨42, 43, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_277 :
    b6r2a_00_odBoxOk 2
      ⟨43, 44, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_278 :
    b6r2a_00_odBoxOk 2
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_279 :
    b6r2a_00_odBoxOk 2
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_280 :
    b6r2a_00_odBoxOk 2
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_281 :
    b6r2a_00_odBoxOk 2
      ⟨47, 48, 4, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_282 :
    b6r2a_00_odBoxOk 2
      ⟨48, 49, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_283 :
    b6r2a_00_odBoxOk 2
      ⟨49, 50, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_284 :
    b6r2a_00_odBoxOk 2
      ⟨50, 51, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_285 :
    b6r2a_00_odBoxOk 2
      ⟨51, 52, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_286 :
    b6r2a_00_odBoxOk 2
      ⟨52, 53, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_287 :
    b6r2a_00_odBoxOk 2
      ⟨53, 54, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_288 :
    b6r2a_00_odBoxOk 2
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_289 :
    b6r2a_00_odBoxOk 2
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_290 :
    b6r2a_00_odBoxOk 2
      ⟨56, 57, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_291 :
    b6r2a_00_odBoxOk 2
      ⟨57, 58, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_292 :
    b6r2a_00_odBoxOk 2
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_293 :
    b6r2a_00_odBoxOk 2
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_294 :
    b6r2a_00_odBoxOk 2
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_295 :
    b6r2a_00_odBoxOk 2
      ⟨31, 32, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_296 :
    b6r2a_00_odBoxOk 2
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_297 :
    b6r2a_00_odBoxOk 2
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_298 :
    b6r2a_00_odBoxOk 2
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_299 :
    b6r2a_00_odBoxOk 2
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_300 :
    b6r2a_00_odBoxOk 2
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_301 :
    b6r2a_00_odBoxOk 2
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_302 :
    b6r2a_00_odBoxOk 2
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_303 :
    b6r2a_00_odBoxOk 2
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_304 :
    b6r2a_00_odBoxOk 2
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_305 :
    b6r2a_00_odBoxOk 2
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_306 :
    b6r2a_00_odBoxOk 2
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_307 :
    b6r2a_00_odBoxOk 2
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_308 :
    b6r2a_00_odBoxOk 2
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_309 :
    b6r2a_00_odBoxOk 2
      ⟨45, 46, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_310 :
    b6r2a_00_odBoxOk 2
      ⟨46, 47, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_311 :
    b6r2a_00_odBoxOk 2
      ⟨47, 48, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_312 :
    b6r2a_00_odBoxOk 2
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_313 :
    b6r2a_00_odBoxOk 2
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_314 :
    b6r2a_00_odBoxOk 2
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_315 :
    b6r2a_00_odBoxOk 2
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_316 :
    b6r2a_00_odBoxOk 2
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_317 :
    b6r2a_00_odBoxOk 2
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_318 :
    b6r2a_00_odBoxOk 2
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_319 :
    b6r2a_00_odBoxOk 2
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_320 :
    b6r2a_00_odBoxOk 2
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_321 :
    b6r2a_00_odBoxOk 2
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_322 :
    b6r2a_00_odBoxOk 2
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_323 :
    b6r2a_00_odBoxOk 2
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_324 :
    b6r2a_00_odBoxOk 2
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_325 :
    b6r2a_00_odBoxOk 2
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_326 :
    b6r2a_00_odBoxOk 2
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_327 :
    b6r2a_00_odBoxOk 2
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_328 :
    b6r2a_00_odBoxOk 2
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_329 :
    b6r2a_00_odBoxOk 2
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_330 :
    b6r2a_00_odBoxOk 2
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_331 :
    b6r2a_00_odBoxOk 2
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_332 :
    b6r2a_00_odBoxOk 2
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      542 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      3 1 (b6r2a_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_59 <|
  hr
private theorem b6r2a_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      661 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      542 128 (b6r2a_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_119 <|
  hr
private theorem b6r2a_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      752 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      661 128 (b6r2a_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_179 <|
  hr
private theorem b6r2a_00_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      114 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      752 128 (b6r2a_00_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_239 <|
  hr
private theorem b6r2a_00_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      36 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      114 16 (b6r2a_00_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_299 <|
  hr
private theorem b6r2a_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      36 2 b6r2a_00_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_00_od2_332 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_00_pPos b6r2a_00_pNeg b6r2a_00_pPosCol b6r2a_00_pNegCol
      10340 10347 27950 27960 20000 2
      48 1
      3 1 b6r2a_00_od2_boxes = true :=
  b6r2a_00_od2_ok_s0 <|
  b6r2a_00_od2_ok_s1 <|
  b6r2a_00_od2_ok_s2 <|
  b6r2a_00_od2_ok_s3 <|
  b6r2a_00_od2_ok_s4 <|
  b6r2a_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
