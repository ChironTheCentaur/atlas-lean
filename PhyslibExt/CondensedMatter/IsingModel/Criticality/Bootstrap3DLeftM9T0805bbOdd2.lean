/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_od2_0 :
    m9t08_05bb_odBoxOk 2
      ⟨48, 49, 16, 57, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_1 :
    m9t08_05bb_odBoxOk 2
      ⟨49, 50, 16, 57, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_2 :
    m9t08_05bb_odBoxOk 2
      ⟨50, 51, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_3 :
    m9t08_05bb_odBoxOk 2
      ⟨51, 52, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_4 :
    m9t08_05bb_odBoxOk 2
      ⟨52, 53, 16, 57, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_5 :
    m9t08_05bb_odBoxOk 2
      ⟨53, 54, 16, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_6 :
    m9t08_05bb_odBoxOk 2
      ⟨54, 55, 16, 57, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_7 :
    m9t08_05bb_odBoxOk 2
      ⟨55, 56, 16, 57, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_8 :
    m9t08_05bb_odBoxOk 2
      ⟨112, 113, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_9 :
    m9t08_05bb_odBoxOk 2
      ⟨113, 114, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_10 :
    m9t08_05bb_odBoxOk 2
      ⟨114, 115, 32, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_11 :
    m9t08_05bb_odBoxOk 2
      ⟨115, 116, 32, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_12 :
    m9t08_05bb_odBoxOk 2
      ⟨232, 233, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_13 :
    m9t08_05bb_odBoxOk 2
      ⟨233, 234, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_14 :
    m9t08_05bb_odBoxOk 2
      ⟨234, 235, 64, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_15 :
    m9t08_05bb_odBoxOk 2
      ⟨235, 236, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_16 :
    m9t08_05bb_odBoxOk 2
      ⟨236, 237, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_17 :
    m9t08_05bb_odBoxOk 2
      ⟨237, 238, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_18 :
    m9t08_05bb_odBoxOk 2
      ⟨238, 239, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_19 :
    m9t08_05bb_odBoxOk 2
      ⟨239, 240, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_20 :
    m9t08_05bb_odBoxOk 2
      ⟨240, 241, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_21 :
    m9t08_05bb_odBoxOk 2
      ⟨241, 242, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_22 :
    m9t08_05bb_odBoxOk 2
      ⟨242, 243, 64, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_23 :
    m9t08_05bb_odBoxOk 2
      ⟨243, 244, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_24 :
    m9t08_05bb_odBoxOk 2
      ⟨244, 245, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_25 :
    m9t08_05bb_odBoxOk 2
      ⟨245, 246, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_26 :
    m9t08_05bb_odBoxOk 2
      ⟨246, 247, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_27 :
    m9t08_05bb_odBoxOk 2
      ⟨247, 248, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_28 :
    m9t08_05bb_odBoxOk 2
      ⟨248, 249, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_29 :
    m9t08_05bb_odBoxOk 2
      ⟨249, 250, 64, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_30 :
    m9t08_05bb_odBoxOk 2
      ⟨250, 251, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_31 :
    m9t08_05bb_odBoxOk 2
      ⟨251, 252, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_32 :
    m9t08_05bb_odBoxOk 2
      ⟨252, 253, 64, 57, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_33 :
    m9t08_05bb_odBoxOk 2
      ⟨253, 254, 64, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_34 :
    m9t08_05bb_odBoxOk 2
      ⟨254, 255, 64, 57, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_35 :
    m9t08_05bb_odBoxOk 2
      ⟨510, 511, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_36 :
    m9t08_05bb_odBoxOk 2
      ⟨511, 512, 128, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_37 :
    m9t08_05bb_odBoxOk 2
      ⟨512, 513, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_38 :
    m9t08_05bb_odBoxOk 2
      ⟨513, 514, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_39 :
    m9t08_05bb_odBoxOk 2
      ⟨514, 515, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_40 :
    m9t08_05bb_odBoxOk 2
      ⟨515, 516, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_41 :
    m9t08_05bb_odBoxOk 2
      ⟨516, 517, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_42 :
    m9t08_05bb_odBoxOk 2
      ⟨517, 518, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_43 :
    m9t08_05bb_odBoxOk 2
      ⟨518, 519, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_44 :
    m9t08_05bb_odBoxOk 2
      ⟨519, 520, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_45 :
    m9t08_05bb_odBoxOk 2
      ⟨520, 521, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_46 :
    m9t08_05bb_odBoxOk 2
      ⟨521, 522, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_47 :
    m9t08_05bb_odBoxOk 2
      ⟨522, 523, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_48 :
    m9t08_05bb_odBoxOk 2
      ⟨523, 524, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_49 :
    m9t08_05bb_odBoxOk 2
      ⟨524, 525, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_50 :
    m9t08_05bb_odBoxOk 2
      ⟨525, 526, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_51 :
    m9t08_05bb_odBoxOk 2
      ⟨526, 527, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_52 :
    m9t08_05bb_odBoxOk 2
      ⟨527, 528, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_53 :
    m9t08_05bb_odBoxOk 2
      ⟨528, 529, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_54 :
    m9t08_05bb_odBoxOk 2
      ⟨529, 530, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_55 :
    m9t08_05bb_odBoxOk 2
      ⟨530, 531, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_56 :
    m9t08_05bb_odBoxOk 2
      ⟨531, 532, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_57 :
    m9t08_05bb_odBoxOk 2
      ⟨532, 533, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_58 :
    m9t08_05bb_odBoxOk 2
      ⟨533, 534, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_59 :
    m9t08_05bb_odBoxOk 2
      ⟨534, 535, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_60 :
    m9t08_05bb_odBoxOk 2
      ⟨535, 536, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_61 :
    m9t08_05bb_odBoxOk 2
      ⟨536, 537, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_62 :
    m9t08_05bb_odBoxOk 2
      ⟨537, 538, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_63 :
    m9t08_05bb_odBoxOk 2
      ⟨538, 539, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_64 :
    m9t08_05bb_odBoxOk 2
      ⟨539, 541, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_65 :
    m9t08_05bb_odBoxOk 2
      ⟨541, 543, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_66 :
    m9t08_05bb_odBoxOk 2
      ⟨543, 545, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_67 :
    m9t08_05bb_odBoxOk 2
      ⟨545, 547, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_68 :
    m9t08_05bb_odBoxOk 2
      ⟨547, 549, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_69 :
    m9t08_05bb_odBoxOk 2
      ⟨549, 551, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_70 :
    m9t08_05bb_odBoxOk 2
      ⟨551, 553, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_71 :
    m9t08_05bb_odBoxOk 2
      ⟨553, 555, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_72 :
    m9t08_05bb_odBoxOk 2
      ⟨555, 557, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_73 :
    m9t08_05bb_odBoxOk 2
      ⟨557, 559, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_74 :
    m9t08_05bb_odBoxOk 2
      ⟨559, 561, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_75 :
    m9t08_05bb_odBoxOk 2
      ⟨561, 563, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_76 :
    m9t08_05bb_odBoxOk 2
      ⟨563, 565, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_77 :
    m9t08_05bb_odBoxOk 2
      ⟨565, 567, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_78 :
    m9t08_05bb_odBoxOk 2
      ⟨567, 569, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_79 :
    m9t08_05bb_odBoxOk 2
      ⟨569, 571, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_80 :
    m9t08_05bb_odBoxOk 2
      ⟨571, 573, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_81 :
    m9t08_05bb_odBoxOk 2
      ⟨573, 575, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_82 :
    m9t08_05bb_odBoxOk 2
      ⟨575, 577, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_83 :
    m9t08_05bb_odBoxOk 2
      ⟨577, 579, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_84 :
    m9t08_05bb_odBoxOk 2
      ⟨579, 581, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_85 :
    m9t08_05bb_odBoxOk 2
      ⟨581, 583, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_86 :
    m9t08_05bb_odBoxOk 2
      ⟨583, 585, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_87 :
    m9t08_05bb_odBoxOk 2
      ⟨585, 587, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_88 :
    m9t08_05bb_odBoxOk 2
      ⟨587, 589, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_89 :
    m9t08_05bb_odBoxOk 2
      ⟨589, 591, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_90 :
    m9t08_05bb_odBoxOk 2
      ⟨591, 593, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_91 :
    m9t08_05bb_odBoxOk 2
      ⟨593, 595, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_92 :
    m9t08_05bb_odBoxOk 2
      ⟨595, 597, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_93 :
    m9t08_05bb_odBoxOk 2
      ⟨597, 599, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_94 :
    m9t08_05bb_odBoxOk 2
      ⟨599, 601, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_95 :
    m9t08_05bb_odBoxOk 2
      ⟨601, 603, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_96 :
    m9t08_05bb_odBoxOk 2
      ⟨603, 605, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_97 :
    m9t08_05bb_odBoxOk 2
      ⟨605, 607, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_98 :
    m9t08_05bb_odBoxOk 2
      ⟨607, 609, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_99 :
    m9t08_05bb_odBoxOk 2
      ⟨609, 611, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_100 :
    m9t08_05bb_odBoxOk 2
      ⟨611, 613, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_101 :
    m9t08_05bb_odBoxOk 2
      ⟨613, 615, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_102 :
    m9t08_05bb_odBoxOk 2
      ⟨615, 617, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_103 :
    m9t08_05bb_odBoxOk 2
      ⟨617, 619, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_104 :
    m9t08_05bb_odBoxOk 2
      ⟨619, 621, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_105 :
    m9t08_05bb_odBoxOk 2
      ⟨621, 623, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_106 :
    m9t08_05bb_odBoxOk 2
      ⟨623, 625, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_107 :
    m9t08_05bb_odBoxOk 2
      ⟨625, 627, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_108 :
    m9t08_05bb_odBoxOk 2
      ⟨627, 629, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_109 :
    m9t08_05bb_odBoxOk 2
      ⟨629, 631, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_110 :
    m9t08_05bb_odBoxOk 2
      ⟨631, 633, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_111 :
    m9t08_05bb_odBoxOk 2
      ⟨633, 635, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_112 :
    m9t08_05bb_odBoxOk 2
      ⟨635, 637, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_113 :
    m9t08_05bb_odBoxOk 2
      ⟨637, 639, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_114 :
    m9t08_05bb_odBoxOk 2
      ⟨639, 641, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_115 :
    m9t08_05bb_odBoxOk 2
      ⟨641, 643, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_116 :
    m9t08_05bb_odBoxOk 2
      ⟨643, 645, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_117 :
    m9t08_05bb_odBoxOk 2
      ⟨645, 647, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_118 :
    m9t08_05bb_odBoxOk 2
      ⟨647, 649, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_119 :
    m9t08_05bb_odBoxOk 2
      ⟨649, 651, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_120 :
    m9t08_05bb_odBoxOk 2
      ⟨651, 653, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_121 :
    m9t08_05bb_odBoxOk 2
      ⟨653, 655, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_122 :
    m9t08_05bb_odBoxOk 2
      ⟨655, 657, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_123 :
    m9t08_05bb_odBoxOk 2
      ⟨657, 659, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_124 :
    m9t08_05bb_odBoxOk 2
      ⟨659, 661, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_125 :
    m9t08_05bb_odBoxOk 2
      ⟨661, 663, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_126 :
    m9t08_05bb_odBoxOk 2
      ⟨663, 665, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_127 :
    m9t08_05bb_odBoxOk 2
      ⟨665, 667, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_128 :
    m9t08_05bb_odBoxOk 2
      ⟨667, 669, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_129 :
    m9t08_05bb_odBoxOk 2
      ⟨669, 671, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_130 :
    m9t08_05bb_odBoxOk 2
      ⟨671, 673, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_131 :
    m9t08_05bb_odBoxOk 2
      ⟨673, 675, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_132 :
    m9t08_05bb_odBoxOk 2
      ⟨675, 677, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_133 :
    m9t08_05bb_odBoxOk 2
      ⟨677, 679, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_134 :
    m9t08_05bb_odBoxOk 2
      ⟨679, 681, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_135 :
    m9t08_05bb_odBoxOk 2
      ⟨681, 683, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_136 :
    m9t08_05bb_odBoxOk 2
      ⟨683, 685, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_137 :
    m9t08_05bb_odBoxOk 2
      ⟨685, 687, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_138 :
    m9t08_05bb_odBoxOk 2
      ⟨687, 689, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_139 :
    m9t08_05bb_odBoxOk 2
      ⟨689, 691, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_140 :
    m9t08_05bb_odBoxOk 2
      ⟨691, 693, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_141 :
    m9t08_05bb_odBoxOk 2
      ⟨693, 695, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_142 :
    m9t08_05bb_odBoxOk 2
      ⟨695, 697, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_143 :
    m9t08_05bb_odBoxOk 2
      ⟨697, 699, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_144 :
    m9t08_05bb_odBoxOk 2
      ⟨699, 701, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_145 :
    m9t08_05bb_odBoxOk 2
      ⟨701, 703, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_146 :
    m9t08_05bb_odBoxOk 2
      ⟨703, 705, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_147 :
    m9t08_05bb_odBoxOk 2
      ⟨705, 707, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_148 :
    m9t08_05bb_odBoxOk 2
      ⟨707, 709, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_149 :
    m9t08_05bb_odBoxOk 2
      ⟨709, 711, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_150 :
    m9t08_05bb_odBoxOk 2
      ⟨711, 713, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_151 :
    m9t08_05bb_odBoxOk 2
      ⟨713, 715, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_152 :
    m9t08_05bb_odBoxOk 2
      ⟨715, 717, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_153 :
    m9t08_05bb_odBoxOk 2
      ⟨717, 719, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_154 :
    m9t08_05bb_odBoxOk 2
      ⟨719, 721, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_155 :
    m9t08_05bb_odBoxOk 2
      ⟨721, 723, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_156 :
    m9t08_05bb_odBoxOk 2
      ⟨723, 725, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_157 :
    m9t08_05bb_odBoxOk 2
      ⟨725, 727, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_158 :
    m9t08_05bb_odBoxOk 2
      ⟨727, 729, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_159 :
    m9t08_05bb_odBoxOk 2
      ⟨729, 731, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_160 :
    m9t08_05bb_odBoxOk 2
      ⟨731, 733, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_161 :
    m9t08_05bb_odBoxOk 2
      ⟨733, 735, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_162 :
    m9t08_05bb_odBoxOk 2
      ⟨735, 737, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_163 :
    m9t08_05bb_odBoxOk 2
      ⟨737, 739, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_164 :
    m9t08_05bb_odBoxOk 2
      ⟨739, 741, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_165 :
    m9t08_05bb_odBoxOk 2
      ⟨741, 743, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_166 :
    m9t08_05bb_odBoxOk 2
      ⟨743, 745, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_167 :
    m9t08_05bb_odBoxOk 2
      ⟨745, 747, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_168 :
    m9t08_05bb_odBoxOk 2
      ⟨747, 751, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_169 :
    m9t08_05bb_odBoxOk 2
      ⟨751, 755, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_170 :
    m9t08_05bb_odBoxOk 2
      ⟨755, 759, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_171 :
    m9t08_05bb_odBoxOk 2
      ⟨759, 763, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_172 :
    m9t08_05bb_odBoxOk 2
      ⟨763, 767, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_173 :
    m9t08_05bb_odBoxOk 2
      ⟨767, 771, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_174 :
    m9t08_05bb_odBoxOk 2
      ⟨771, 775, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_175 :
    m9t08_05bb_odBoxOk 2
      ⟨775, 779, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_176 :
    m9t08_05bb_odBoxOk 2
      ⟨779, 783, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_177 :
    m9t08_05bb_odBoxOk 2
      ⟨783, 787, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_178 :
    m9t08_05bb_odBoxOk 2
      ⟨787, 791, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_179 :
    m9t08_05bb_odBoxOk 2
      ⟨791, 795, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_180 :
    m9t08_05bb_odBoxOk 2
      ⟨795, 799, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_181 :
    m9t08_05bb_odBoxOk 2
      ⟨799, 803, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_182 :
    m9t08_05bb_odBoxOk 2
      ⟨803, 807, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_183 :
    m9t08_05bb_odBoxOk 2
      ⟨807, 811, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_184 :
    m9t08_05bb_odBoxOk 2
      ⟨811, 815, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_185 :
    m9t08_05bb_odBoxOk 2
      ⟨815, 819, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_186 :
    m9t08_05bb_odBoxOk 2
      ⟨819, 823, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_187 :
    m9t08_05bb_odBoxOk 2
      ⟨823, 827, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_188 :
    m9t08_05bb_odBoxOk 2
      ⟨827, 831, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_189 :
    m9t08_05bb_odBoxOk 2
      ⟨831, 835, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_190 :
    m9t08_05bb_odBoxOk 2
      ⟨835, 839, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_191 :
    m9t08_05bb_odBoxOk 2
      ⟨839, 843, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_192 :
    m9t08_05bb_odBoxOk 2
      ⟨843, 847, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_193 :
    m9t08_05bb_odBoxOk 2
      ⟨847, 851, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_194 :
    m9t08_05bb_odBoxOk 2
      ⟨851, 855, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_195 :
    m9t08_05bb_odBoxOk 2
      ⟨855, 859, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_196 :
    m9t08_05bb_odBoxOk 2
      ⟨859, 867, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_197 :
    m9t08_05bb_odBoxOk 2
      ⟨867, 875, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_198 :
    m9t08_05bb_odBoxOk 2
      ⟨875, 883, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_199 :
    m9t08_05bb_odBoxOk 2
      ⟨883, 891, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_200 :
    m9t08_05bb_odBoxOk 2
      ⟨891, 899, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_201 :
    m9t08_05bb_odBoxOk 2
      ⟨899, 907, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_202 :
    m9t08_05bb_odBoxOk 2
      ⟨907, 915, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_203 :
    m9t08_05bb_odBoxOk 2
      ⟨915, 923, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_204 :
    m9t08_05bb_odBoxOk 2
      ⟨923, 931, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_205 :
    m9t08_05bb_odBoxOk 2
      ⟨931, 939, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_206 :
    m9t08_05bb_odBoxOk 2
      ⟨939, 947, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_207 :
    m9t08_05bb_odBoxOk 2
      ⟨947, 955, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_208 :
    m9t08_05bb_odBoxOk 2
      ⟨955, 963, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_209 :
    m9t08_05bb_odBoxOk 2
      ⟨963, 971, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_210 :
    m9t08_05bb_odBoxOk 2
      ⟨971, 979, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_211 :
    m9t08_05bb_odBoxOk 2
      ⟨979, 987, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_212 :
    m9t08_05bb_odBoxOk 2
      ⟨987, 995, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_213 :
    m9t08_05bb_odBoxOk 2
      ⟨995, 1003, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_214 :
    m9t08_05bb_odBoxOk 2
      ⟨1003, 1011, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_215 :
    m9t08_05bb_odBoxOk 2
      ⟨1011, 1019, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_216 :
    m9t08_05bb_odBoxOk 2
      ⟨1019, 1027, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_217 :
    m9t08_05bb_odBoxOk 2
      ⟨1027, 1035, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_218 :
    m9t08_05bb_odBoxOk 2
      ⟨1035, 1043, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_219 :
    m9t08_05bb_odBoxOk 2
      ⟨1043, 1051, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_220 :
    m9t08_05bb_odBoxOk 2
      ⟨1051, 1059, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_221 :
    m9t08_05bb_odBoxOk 2
      ⟨1059, 1067, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_222 :
    m9t08_05bb_odBoxOk 2
      ⟨1067, 1083, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_223 :
    m9t08_05bb_odBoxOk 2
      ⟨1083, 1099, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_224 :
    m9t08_05bb_odBoxOk 2
      ⟨1099, 1115, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_225 :
    m9t08_05bb_odBoxOk 2
      ⟨1115, 1131, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_226 :
    m9t08_05bb_odBoxOk 2
      ⟨1131, 1147, 128, 52, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_227 :
    m9t08_05bb_odBoxOk 2
      ⟨1147, 1163, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_228 :
    m9t08_05bb_odBoxOk 2
      ⟨1163, 1179, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_229 :
    m9t08_05bb_odBoxOk 2
      ⟨1179, 1195, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_230 :
    m9t08_05bb_odBoxOk 2
      ⟨1195, 1211, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_231 :
    m9t08_05bb_odBoxOk 2
      ⟨1211, 1227, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_232 :
    m9t08_05bb_odBoxOk 2
      ⟨1227, 1243, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_233 :
    m9t08_05bb_odBoxOk 2
      ⟨1243, 1259, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_234 :
    m9t08_05bb_odBoxOk 2
      ⟨1259, 1275, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_235 :
    m9t08_05bb_odBoxOk 2
      ⟨1275, 1291, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_236 :
    m9t08_05bb_odBoxOk 2
      ⟨1291, 1307, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_237 :
    m9t08_05bb_odBoxOk 2
      ⟨1307, 1323, 128, 50, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_238 :
    m9t08_05bb_odBoxOk 2
      ⟨1323, 1339, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_239 :
    m9t08_05bb_odBoxOk 2
      ⟨1339, 1355, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_240 :
    m9t08_05bb_odBoxOk 2
      ⟨1355, 1371, 128, 50, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_241 :
    m9t08_05bb_odBoxOk 2
      ⟨1371, 1387, 128, 50, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_242 :
    m9t08_05bb_odBoxOk 2
      ⟨1387, 1419, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_243 :
    m9t08_05bb_odBoxOk 2
      ⟨1419, 1451, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_244 :
    m9t08_05bb_odBoxOk 2
      ⟨1451, 1483, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_245 :
    m9t08_05bb_odBoxOk 2
      ⟨1483, 1515, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_246 :
    m9t08_05bb_odBoxOk 2
      ⟨1515, 1547, 128, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_247 :
    m9t08_05bb_odBoxOk 2
      ⟨1547, 1579, 128, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_248 :
    m9t08_05bb_odBoxOk 2
      ⟨1579, 1611, 128, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_249 :
    m9t08_05bb_odBoxOk 2
      ⟨1611, 1643, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_250 :
    m9t08_05bb_odBoxOk 2
      ⟨1643, 1675, 128, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_251 :
    m9t08_05bb_odBoxOk 2
      ⟨1675, 1707, 128, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_252 :
    m9t08_05bb_odBoxOk 2
      ⟨1707, 1739, 128, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_253 :
    m9t08_05bb_odBoxOk 2
      ⟨1739, 1771, 128, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_254 :
    m9t08_05bb_odBoxOk 2
      ⟨1771, 1803, 128, 47, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_255 :
    m9t08_05bb_odBoxOk 2
      ⟨1803, 1835, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_256 :
    m9t08_05bb_odBoxOk 2
      ⟨1835, 1867, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_257 :
    m9t08_05bb_odBoxOk 2
      ⟨1867, 1899, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_258 :
    m9t08_05bb_odBoxOk 2
      ⟨1899, 1931, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_259 :
    m9t08_05bb_odBoxOk 2
      ⟨1931, 1995, 128, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_260 :
    m9t08_05bb_odBoxOk 2
      ⟨1995, 2059, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_261 :
    m9t08_05bb_odBoxOk 2
      ⟨2059, 2123, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_262 :
    m9t08_05bb_odBoxOk 2
      ⟨2123, 2187, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_263 :
    m9t08_05bb_odBoxOk 2
      ⟨2187, 2251, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_264 :
    m9t08_05bb_odBoxOk 2
      ⟨2251, 2315, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_265 :
    m9t08_05bb_odBoxOk 2
      ⟨2315, 2379, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_266 :
    m9t08_05bb_odBoxOk 2
      ⟨2379, 2443, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_267 :
    m9t08_05bb_odBoxOk 2
      ⟨2443, 2507, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_268 :
    m9t08_05bb_odBoxOk 2
      ⟨2507, 2571, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_269 :
    m9t08_05bb_odBoxOk 2
      ⟨2571, 2635, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_270 :
    m9t08_05bb_odBoxOk 2
      ⟨2635, 2699, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_271 :
    m9t08_05bb_odBoxOk 2
      ⟨2699, 2763, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_272 :
    m9t08_05bb_odBoxOk 2
      ⟨2763, 2827, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_273 :
    m9t08_05bb_odBoxOk 2
      ⟨2827, 2891, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_274 :
    m9t08_05bb_odBoxOk 2
      ⟨2891, 2955, 128, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_275 :
    m9t08_05bb_odBoxOk 2
      ⟨2955, 3019, 128, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_276 :
    m9t08_05bb_odBoxOk 2
      ⟨3019, 3083, 128, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_277 :
    m9t08_05bb_odBoxOk 2
      ⟨3083, 3211, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_278 :
    m9t08_05bb_odBoxOk 2
      ⟨3211, 3339, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_279 :
    m9t08_05bb_odBoxOk 2
      ⟨3339, 3467, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_280 :
    m9t08_05bb_odBoxOk 2
      ⟨3467, 3595, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_281 :
    m9t08_05bb_odBoxOk 2
      ⟨3595, 3723, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_282 :
    m9t08_05bb_odBoxOk 2
      ⟨3723, 3851, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_283 :
    m9t08_05bb_odBoxOk 2
      ⟨3851, 3979, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_284 :
    m9t08_05bb_odBoxOk 2
      ⟨3979, 4107, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_285 :
    m9t08_05bb_odBoxOk 2
      ⟨4107, 4235, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_286 :
    m9t08_05bb_odBoxOk 2
      ⟨4235, 4363, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_287 :
    m9t08_05bb_odBoxOk 2
      ⟨4363, 4491, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_288 :
    m9t08_05bb_odBoxOk 2
      ⟨4491, 4619, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_289 :
    m9t08_05bb_odBoxOk 2
      ⟨4619, 4747, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_290 :
    m9t08_05bb_odBoxOk 2
      ⟨4747, 4875, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_291 :
    m9t08_05bb_odBoxOk 2
      ⟨4875, 5003, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_292 :
    m9t08_05bb_odBoxOk 2
      ⟨5003, 5131, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_293 :
    m9t08_05bb_odBoxOk 2
      ⟨5131, 5259, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_294 :
    m9t08_05bb_odBoxOk 2
      ⟨5259, 5387, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_295 :
    m9t08_05bb_odBoxOk 2
      ⟨5387, 5643, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_296 :
    m9t08_05bb_odBoxOk 2
      ⟨5643, 5899, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_297 :
    m9t08_05bb_odBoxOk 2
      ⟨5899, 6155, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_298 :
    m9t08_05bb_odBoxOk 2
      ⟨6155, 6411, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_299 :
    m9t08_05bb_odBoxOk 2
      ⟨6411, 6667, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_300 :
    m9t08_05bb_odBoxOk 2
      ⟨6667, 6923, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_301 :
    m9t08_05bb_odBoxOk 2
      ⟨6923, 7179, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_302 :
    m9t08_05bb_odBoxOk 2
      ⟨14358, 14859, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_303 :
    m9t08_05bb_odBoxOk 2
      ⟨14859, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      535 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      3 1 (m9t08_05bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_59 <|
  hr
private theorem m9t08_05bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      651 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      535 128 (m9t08_05bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_119 <|
  hr
private theorem m9t08_05bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      795 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      651 128 (m9t08_05bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_179 <|
  hr
private theorem m9t08_05bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      1355 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      795 128 (m9t08_05bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_239 <|
  hr
private theorem m9t08_05bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      6667 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      1355 128 (m9t08_05bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_299 <|
  hr
private theorem m9t08_05bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      6667 128 m9t08_05bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od2_303 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 2
      60 1
      3 1 m9t08_05bb_od2_boxes = true :=
  m9t08_05bb_od2_ok_s0 <|
  m9t08_05bb_od2_ok_s1 <|
  m9t08_05bb_od2_ok_s2 <|
  m9t08_05bb_od2_ok_s3 <|
  m9t08_05bb_od2_ok_s4 <|
  m9t08_05bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
