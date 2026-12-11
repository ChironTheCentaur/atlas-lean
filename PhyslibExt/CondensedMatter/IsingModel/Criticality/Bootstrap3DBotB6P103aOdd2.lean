/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103aCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.51805]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6p1_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03a_od2_0 :
    b6p1_03a_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_1 :
    b6p1_03a_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_2 :
    b6p1_03a_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_3 :
    b6p1_03a_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_4 :
    b6p1_03a_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_5 :
    b6p1_03a_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_6 :
    b6p1_03a_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_7 :
    b6p1_03a_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_8 :
    b6p1_03a_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_9 :
    b6p1_03a_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_10 :
    b6p1_03a_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_11 :
    b6p1_03a_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_12 :
    b6p1_03a_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_13 :
    b6p1_03a_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_14 :
    b6p1_03a_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_15 :
    b6p1_03a_odBoxOk 2
      ⟨242, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_16 :
    b6p1_03a_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_17 :
    b6p1_03a_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_18 :
    b6p1_03a_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_19 :
    b6p1_03a_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_20 :
    b6p1_03a_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_21 :
    b6p1_03a_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_22 :
    b6p1_03a_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_23 :
    b6p1_03a_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_24 :
    b6p1_03a_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_25 :
    b6p1_03a_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_26 :
    b6p1_03a_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_27 :
    b6p1_03a_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_28 :
    b6p1_03a_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_29 :
    b6p1_03a_odBoxOk 2
      ⟨256, 257, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_30 :
    b6p1_03a_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_31 :
    b6p1_03a_odBoxOk 2
      ⟨516, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_32 :
    b6p1_03a_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_33 :
    b6p1_03a_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_34 :
    b6p1_03a_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_35 :
    b6p1_03a_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_36 :
    b6p1_03a_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_37 :
    b6p1_03a_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_38 :
    b6p1_03a_odBoxOk 2
      ⟨523, 525, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_39 :
    b6p1_03a_odBoxOk 2
      ⟨525, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_40 :
    b6p1_03a_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_41 :
    b6p1_03a_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_42 :
    b6p1_03a_odBoxOk 2
      ⟨531, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_43 :
    b6p1_03a_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_44 :
    b6p1_03a_odBoxOk 2
      ⟨535, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_45 :
    b6p1_03a_odBoxOk 2
      ⟨537, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_46 :
    b6p1_03a_odBoxOk 2
      ⟨539, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_47 :
    b6p1_03a_odBoxOk 2
      ⟨541, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_48 :
    b6p1_03a_odBoxOk 2
      ⟨543, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_49 :
    b6p1_03a_odBoxOk 2
      ⟨545, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_50 :
    b6p1_03a_odBoxOk 2
      ⟨547, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_51 :
    b6p1_03a_odBoxOk 2
      ⟨549, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_52 :
    b6p1_03a_odBoxOk 2
      ⟨551, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_53 :
    b6p1_03a_odBoxOk 2
      ⟨553, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_54 :
    b6p1_03a_odBoxOk 2
      ⟨555, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_55 :
    b6p1_03a_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_56 :
    b6p1_03a_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_57 :
    b6p1_03a_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_58 :
    b6p1_03a_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_59 :
    b6p1_03a_odBoxOk 2
      ⟨565, 567, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_60 :
    b6p1_03a_odBoxOk 2
      ⟨567, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_61 :
    b6p1_03a_odBoxOk 2
      ⟨569, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_62 :
    b6p1_03a_odBoxOk 2
      ⟨571, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_63 :
    b6p1_03a_odBoxOk 2
      ⟨573, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_64 :
    b6p1_03a_odBoxOk 2
      ⟨575, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_65 :
    b6p1_03a_odBoxOk 2
      ⟨577, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_66 :
    b6p1_03a_odBoxOk 2
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_67 :
    b6p1_03a_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_68 :
    b6p1_03a_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_69 :
    b6p1_03a_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_70 :
    b6p1_03a_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_71 :
    b6p1_03a_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_72 :
    b6p1_03a_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_73 :
    b6p1_03a_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_74 :
    b6p1_03a_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_75 :
    b6p1_03a_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_76 :
    b6p1_03a_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_77 :
    b6p1_03a_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_78 :
    b6p1_03a_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_79 :
    b6p1_03a_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_80 :
    b6p1_03a_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_81 :
    b6p1_03a_odBoxOk 2
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_82 :
    b6p1_03a_odBoxOk 2
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_83 :
    b6p1_03a_odBoxOk 2
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_84 :
    b6p1_03a_odBoxOk 2
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_85 :
    b6p1_03a_odBoxOk 2
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_86 :
    b6p1_03a_odBoxOk 2
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_87 :
    b6p1_03a_odBoxOk 2
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_88 :
    b6p1_03a_odBoxOk 2
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_89 :
    b6p1_03a_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_90 :
    b6p1_03a_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_91 :
    b6p1_03a_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_92 :
    b6p1_03a_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_93 :
    b6p1_03a_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_94 :
    b6p1_03a_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_95 :
    b6p1_03a_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_96 :
    b6p1_03a_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_97 :
    b6p1_03a_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_98 :
    b6p1_03a_odBoxOk 2
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_99 :
    b6p1_03a_odBoxOk 2
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_100 :
    b6p1_03a_odBoxOk 2
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_101 :
    b6p1_03a_odBoxOk 2
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_102 :
    b6p1_03a_odBoxOk 2
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_103 :
    b6p1_03a_odBoxOk 2
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_104 :
    b6p1_03a_odBoxOk 2
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_105 :
    b6p1_03a_odBoxOk 2
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_106 :
    b6p1_03a_odBoxOk 2
      ⟨659, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_107 :
    b6p1_03a_odBoxOk 2
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_108 :
    b6p1_03a_odBoxOk 2
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_109 :
    b6p1_03a_odBoxOk 2
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_110 :
    b6p1_03a_odBoxOk 2
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_111 :
    b6p1_03a_odBoxOk 2
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_112 :
    b6p1_03a_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_113 :
    b6p1_03a_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_114 :
    b6p1_03a_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_115 :
    b6p1_03a_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_116 :
    b6p1_03a_odBoxOk 2
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_117 :
    b6p1_03a_odBoxOk 2
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_118 :
    b6p1_03a_odBoxOk 2
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_119 :
    b6p1_03a_odBoxOk 2
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_120 :
    b6p1_03a_odBoxOk 2
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_121 :
    b6p1_03a_odBoxOk 2
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_122 :
    b6p1_03a_odBoxOk 2
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_123 :
    b6p1_03a_odBoxOk 2
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_124 :
    b6p1_03a_odBoxOk 2
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_125 :
    b6p1_03a_odBoxOk 2
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_126 :
    b6p1_03a_odBoxOk 2
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_127 :
    b6p1_03a_odBoxOk 2
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_128 :
    b6p1_03a_odBoxOk 2
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_129 :
    b6p1_03a_odBoxOk 2
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_130 :
    b6p1_03a_odBoxOk 2
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_131 :
    b6p1_03a_odBoxOk 2
      ⟨709, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_132 :
    b6p1_03a_odBoxOk 2
      ⟨711, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_133 :
    b6p1_03a_odBoxOk 2
      ⟨713, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_134 :
    b6p1_03a_odBoxOk 2
      ⟨715, 719, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_135 :
    b6p1_03a_odBoxOk 2
      ⟨719, 723, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_136 :
    b6p1_03a_odBoxOk 2
      ⟨723, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_137 :
    b6p1_03a_odBoxOk 2
      ⟨727, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_138 :
    b6p1_03a_odBoxOk 2
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_139 :
    b6p1_03a_odBoxOk 2
      ⟨735, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_140 :
    b6p1_03a_odBoxOk 2
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_141 :
    b6p1_03a_odBoxOk 2
      ⟨743, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_142 :
    b6p1_03a_odBoxOk 2
      ⟨747, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_143 :
    b6p1_03a_odBoxOk 2
      ⟨751, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_144 :
    b6p1_03a_odBoxOk 2
      ⟨755, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_145 :
    b6p1_03a_odBoxOk 2
      ⟨759, 763, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_146 :
    b6p1_03a_odBoxOk 2
      ⟨763, 767, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_147 :
    b6p1_03a_odBoxOk 2
      ⟨767, 771, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_148 :
    b6p1_03a_odBoxOk 2
      ⟨771, 775, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_149 :
    b6p1_03a_odBoxOk 2
      ⟨775, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_150 :
    b6p1_03a_odBoxOk 2
      ⟨779, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_151 :
    b6p1_03a_odBoxOk 2
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_152 :
    b6p1_03a_odBoxOk 2
      ⟨787, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_153 :
    b6p1_03a_odBoxOk 2
      ⟨791, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_154 :
    b6p1_03a_odBoxOk 2
      ⟨795, 799, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_155 :
    b6p1_03a_odBoxOk 2
      ⟨799, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_156 :
    b6p1_03a_odBoxOk 2
      ⟨803, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_157 :
    b6p1_03a_odBoxOk 2
      ⟨807, 815, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_158 :
    b6p1_03a_odBoxOk 2
      ⟨815, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_159 :
    b6p1_03a_odBoxOk 2
      ⟨823, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_160 :
    b6p1_03a_odBoxOk 2
      ⟨831, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_161 :
    b6p1_03a_odBoxOk 2
      ⟨839, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_162 :
    b6p1_03a_odBoxOk 2
      ⟨847, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_163 :
    b6p1_03a_odBoxOk 2
      ⟨855, 863, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_164 :
    b6p1_03a_odBoxOk 2
      ⟨863, 871, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_165 :
    b6p1_03a_odBoxOk 2
      ⟨871, 879, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_166 :
    b6p1_03a_odBoxOk 2
      ⟨879, 887, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_167 :
    b6p1_03a_odBoxOk 2
      ⟨887, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_168 :
    b6p1_03a_odBoxOk 2
      ⟨895, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_169 :
    b6p1_03a_odBoxOk 2
      ⟨903, 911, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_170 :
    b6p1_03a_odBoxOk 2
      ⟨911, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_171 :
    b6p1_03a_odBoxOk 2
      ⟨919, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_172 :
    b6p1_03a_odBoxOk 2
      ⟨927, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_173 :
    b6p1_03a_odBoxOk 2
      ⟨935, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_174 :
    b6p1_03a_odBoxOk 2
      ⟨943, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_175 :
    b6p1_03a_odBoxOk 2
      ⟨951, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_176 :
    b6p1_03a_odBoxOk 2
      ⟨959, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_177 :
    b6p1_03a_odBoxOk 2
      ⟨967, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_178 :
    b6p1_03a_odBoxOk 2
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_179 :
    b6p1_03a_odBoxOk 2
      ⟨983, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_180 :
    b6p1_03a_odBoxOk 2
      ⟨991, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_181 :
    b6p1_03a_odBoxOk 2
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_182 :
    b6p1_03a_odBoxOk 2
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_183 :
    b6p1_03a_odBoxOk 2
      ⟨1015, 1031, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_184 :
    b6p1_03a_odBoxOk 2
      ⟨1031, 1047, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_185 :
    b6p1_03a_odBoxOk 2
      ⟨1047, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_186 :
    b6p1_03a_odBoxOk 2
      ⟨1063, 1079, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_187 :
    b6p1_03a_odBoxOk 2
      ⟨1079, 1095, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_188 :
    b6p1_03a_odBoxOk 2
      ⟨1095, 1111, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_189 :
    b6p1_03a_odBoxOk 2
      ⟨1111, 1127, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_190 :
    b6p1_03a_odBoxOk 2
      ⟨1127, 1143, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_191 :
    b6p1_03a_odBoxOk 2
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_192 :
    b6p1_03a_odBoxOk 2
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_193 :
    b6p1_03a_odBoxOk 2
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_194 :
    b6p1_03a_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_195 :
    b6p1_03a_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_196 :
    b6p1_03a_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_197 :
    b6p1_03a_odBoxOk 2
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_198 :
    b6p1_03a_odBoxOk 2
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_199 :
    b6p1_03a_odBoxOk 2
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_200 :
    b6p1_03a_odBoxOk 2
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_201 :
    b6p1_03a_odBoxOk 2
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_202 :
    b6p1_03a_odBoxOk 2
      ⟨1319, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_203 :
    b6p1_03a_odBoxOk 2
      ⟨1351, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_204 :
    b6p1_03a_odBoxOk 2
      ⟨1383, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_205 :
    b6p1_03a_odBoxOk 2
      ⟨1415, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_206 :
    b6p1_03a_odBoxOk 2
      ⟨1447, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_207 :
    b6p1_03a_odBoxOk 2
      ⟨1479, 1511, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_208 :
    b6p1_03a_odBoxOk 2
      ⟨1511, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_209 :
    b6p1_03a_odBoxOk 2
      ⟨1543, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_210 :
    b6p1_03a_odBoxOk 2
      ⟨1575, 1607, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_211 :
    b6p1_03a_odBoxOk 2
      ⟨1607, 1639, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_212 :
    b6p1_03a_odBoxOk 2
      ⟨1639, 1671, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_213 :
    b6p1_03a_odBoxOk 2
      ⟨1671, 1703, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_214 :
    b6p1_03a_odBoxOk 2
      ⟨1703, 1735, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_215 :
    b6p1_03a_odBoxOk 2
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_216 :
    b6p1_03a_odBoxOk 2
      ⟨1767, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_217 :
    b6p1_03a_odBoxOk 2
      ⟨1799, 1831, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_218 :
    b6p1_03a_odBoxOk 2
      ⟨1831, 1895, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_219 :
    b6p1_03a_odBoxOk 2
      ⟨1895, 1959, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_220 :
    b6p1_03a_odBoxOk 2
      ⟨1959, 2023, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_221 :
    b6p1_03a_odBoxOk 2
      ⟨2023, 2087, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_222 :
    b6p1_03a_odBoxOk 2
      ⟨2087, 2151, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_223 :
    b6p1_03a_odBoxOk 2
      ⟨2151, 2215, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_224 :
    b6p1_03a_odBoxOk 2
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_225 :
    b6p1_03a_odBoxOk 2
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_226 :
    b6p1_03a_odBoxOk 2
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_227 :
    b6p1_03a_odBoxOk 2
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_228 :
    b6p1_03a_odBoxOk 2
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_229 :
    b6p1_03a_odBoxOk 2
      ⟨2535, 2599, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_230 :
    b6p1_03a_odBoxOk 2
      ⟨2599, 2663, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_231 :
    b6p1_03a_odBoxOk 2
      ⟨2663, 2727, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_232 :
    b6p1_03a_odBoxOk 2
      ⟨2727, 2855, 128, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_233 :
    b6p1_03a_odBoxOk 2
      ⟨2855, 2983, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_234 :
    b6p1_03a_odBoxOk 2
      ⟨2983, 3111, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_235 :
    b6p1_03a_odBoxOk 2
      ⟨3111, 3239, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_236 :
    b6p1_03a_odBoxOk 2
      ⟨3239, 3367, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_237 :
    b6p1_03a_odBoxOk 2
      ⟨3367, 3495, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_238 :
    b6p1_03a_odBoxOk 2
      ⟨3495, 3623, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_239 :
    b6p1_03a_odBoxOk 2
      ⟨3623, 3751, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_240 :
    b6p1_03a_odBoxOk 2
      ⟨3751, 3879, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_241 :
    b6p1_03a_odBoxOk 2
      ⟨3879, 4007, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_242 :
    b6p1_03a_odBoxOk 2
      ⟨4007, 4135, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_243 :
    b6p1_03a_odBoxOk 2
      ⟨4135, 4263, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_244 :
    b6p1_03a_odBoxOk 2
      ⟨4263, 4391, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_245 :
    b6p1_03a_odBoxOk 2
      ⟨4391, 4519, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_246 :
    b6p1_03a_odBoxOk 2
      ⟨4519, 4775, 128, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_247 :
    b6p1_03a_odBoxOk 2
      ⟨4775, 5031, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_248 :
    b6p1_03a_odBoxOk 2
      ⟨5031, 5287, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_249 :
    b6p1_03a_odBoxOk 2
      ⟨5287, 5543, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_250 :
    b6p1_03a_odBoxOk 2
      ⟨5543, 5799, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_251 :
    b6p1_03a_odBoxOk 2
      ⟨5799, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      567 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      3 1 (b6p1_03a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_59 <|
  hr
private theorem b6p1_03a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      687 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      567 128 (b6p1_03a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_119 <|
  hr
private theorem b6p1_03a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      991 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      687 128 (b6p1_03a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_179 <|
  hr
private theorem b6p1_03a_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      3751 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      991 128 (b6p1_03a_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_239 <|
  hr
private theorem b6p1_03a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      3751 128 b6p1_03a_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03a_od2_251 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1_03a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03a_pPos b6p1_03a_pNeg b6p1_03a_pPosCol b6p1_03a_pNegCol
      10354 10361 27880 27890 20000 2
      48 1
      3 1 b6p1_03a_od2_boxes = true :=
  b6p1_03a_od2_ok_s0 <|
  b6p1_03a_od2_ok_s1 <|
  b6p1_03a_od2_ok_s2 <|
  b6p1_03a_od2_ok_s3 <|
  b6p1_03a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
