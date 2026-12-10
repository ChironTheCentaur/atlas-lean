/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205bCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6s2_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_05b_od2_0 :
    b6s2_05b_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_1 :
    b6s2_05b_odBoxOk 2
      ⟨25, 26, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_2 :
    b6s2_05b_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_3 :
    b6s2_05b_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_4 :
    b6s2_05b_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_5 :
    b6s2_05b_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_6 :
    b6s2_05b_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_7 :
    b6s2_05b_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_8 :
    b6s2_05b_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_9 :
    b6s2_05b_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_10 :
    b6s2_05b_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_11 :
    b6s2_05b_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_12 :
    b6s2_05b_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_13 :
    b6s2_05b_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_14 :
    b6s2_05b_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_15 :
    b6s2_05b_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_16 :
    b6s2_05b_odBoxOk 2
      ⟨122, 123, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_17 :
    b6s2_05b_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_18 :
    b6s2_05b_odBoxOk 2
      ⟨247, 248, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_19 :
    b6s2_05b_odBoxOk 2
      ⟨248, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_20 :
    b6s2_05b_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_21 :
    b6s2_05b_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_22 :
    b6s2_05b_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_23 :
    b6s2_05b_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_24 :
    b6s2_05b_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_25 :
    b6s2_05b_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_26 :
    b6s2_05b_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_27 :
    b6s2_05b_odBoxOk 2
      ⟨256, 257, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_28 :
    b6s2_05b_odBoxOk 2
      ⟨514, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_29 :
    b6s2_05b_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_30 :
    b6s2_05b_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_31 :
    b6s2_05b_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_32 :
    b6s2_05b_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_33 :
    b6s2_05b_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_34 :
    b6s2_05b_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_35 :
    b6s2_05b_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_36 :
    b6s2_05b_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_37 :
    b6s2_05b_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_38 :
    b6s2_05b_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_39 :
    b6s2_05b_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_40 :
    b6s2_05b_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_41 :
    b6s2_05b_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_42 :
    b6s2_05b_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_43 :
    b6s2_05b_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_44 :
    b6s2_05b_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_45 :
    b6s2_05b_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_46 :
    b6s2_05b_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_47 :
    b6s2_05b_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_48 :
    b6s2_05b_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_49 :
    b6s2_05b_odBoxOk 2
      ⟨535, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_50 :
    b6s2_05b_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_51 :
    b6s2_05b_odBoxOk 2
      ⟨539, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_52 :
    b6s2_05b_odBoxOk 2
      ⟨541, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_53 :
    b6s2_05b_odBoxOk 2
      ⟨543, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_54 :
    b6s2_05b_odBoxOk 2
      ⟨545, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_55 :
    b6s2_05b_odBoxOk 2
      ⟨547, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_56 :
    b6s2_05b_odBoxOk 2
      ⟨549, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_57 :
    b6s2_05b_odBoxOk 2
      ⟨551, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_58 :
    b6s2_05b_odBoxOk 2
      ⟨553, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_59 :
    b6s2_05b_odBoxOk 2
      ⟨555, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_60 :
    b6s2_05b_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_61 :
    b6s2_05b_odBoxOk 2
      ⟨559, 561, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_62 :
    b6s2_05b_odBoxOk 2
      ⟨561, 563, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_63 :
    b6s2_05b_odBoxOk 2
      ⟨563, 565, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_64 :
    b6s2_05b_odBoxOk 2
      ⟨565, 567, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_65 :
    b6s2_05b_odBoxOk 2
      ⟨567, 569, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_66 :
    b6s2_05b_odBoxOk 2
      ⟨569, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_67 :
    b6s2_05b_odBoxOk 2
      ⟨571, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_68 :
    b6s2_05b_odBoxOk 2
      ⟨575, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_69 :
    b6s2_05b_odBoxOk 2
      ⟨579, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_70 :
    b6s2_05b_odBoxOk 2
      ⟨583, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_71 :
    b6s2_05b_odBoxOk 2
      ⟨587, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_72 :
    b6s2_05b_odBoxOk 2
      ⟨591, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_73 :
    b6s2_05b_odBoxOk 2
      ⟨595, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_74 :
    b6s2_05b_odBoxOk 2
      ⟨599, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_75 :
    b6s2_05b_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_76 :
    b6s2_05b_odBoxOk 2
      ⟨607, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_77 :
    b6s2_05b_odBoxOk 2
      ⟨611, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_78 :
    b6s2_05b_odBoxOk 2
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_79 :
    b6s2_05b_odBoxOk 2
      ⟨619, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_80 :
    b6s2_05b_odBoxOk 2
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_81 :
    b6s2_05b_odBoxOk 2
      ⟨627, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_82 :
    b6s2_05b_odBoxOk 2
      ⟨631, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_83 :
    b6s2_05b_odBoxOk 2
      ⟨635, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_84 :
    b6s2_05b_odBoxOk 2
      ⟨639, 643, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_85 :
    b6s2_05b_odBoxOk 2
      ⟨643, 647, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_86 :
    b6s2_05b_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_87 :
    b6s2_05b_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_88 :
    b6s2_05b_odBoxOk 2
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_89 :
    b6s2_05b_odBoxOk 2
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_90 :
    b6s2_05b_odBoxOk 2
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_91 :
    b6s2_05b_odBoxOk 2
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_92 :
    b6s2_05b_odBoxOk 2
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_93 :
    b6s2_05b_odBoxOk 2
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_94 :
    b6s2_05b_odBoxOk 2
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_95 :
    b6s2_05b_odBoxOk 2
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_96 :
    b6s2_05b_odBoxOk 2
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_97 :
    b6s2_05b_odBoxOk 2
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_98 :
    b6s2_05b_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_99 :
    b6s2_05b_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_100 :
    b6s2_05b_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_101 :
    b6s2_05b_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_102 :
    b6s2_05b_odBoxOk 2
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_103 :
    b6s2_05b_odBoxOk 2
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_104 :
    b6s2_05b_odBoxOk 2
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_105 :
    b6s2_05b_odBoxOk 2
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_106 :
    b6s2_05b_odBoxOk 2
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_107 :
    b6s2_05b_odBoxOk 2
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_108 :
    b6s2_05b_odBoxOk 2
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_109 :
    b6s2_05b_odBoxOk 2
      ⟨693, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_110 :
    b6s2_05b_odBoxOk 2
      ⟨695, 697, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_111 :
    b6s2_05b_odBoxOk 2
      ⟨697, 699, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_112 :
    b6s2_05b_odBoxOk 2
      ⟨699, 701, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_113 :
    b6s2_05b_odBoxOk 2
      ⟨701, 703, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_114 :
    b6s2_05b_odBoxOk 2
      ⟨703, 705, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_115 :
    b6s2_05b_odBoxOk 2
      ⟨705, 707, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_116 :
    b6s2_05b_odBoxOk 2
      ⟨707, 709, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_117 :
    b6s2_05b_odBoxOk 2
      ⟨709, 711, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_118 :
    b6s2_05b_odBoxOk 2
      ⟨711, 713, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_119 :
    b6s2_05b_odBoxOk 2
      ⟨713, 715, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_120 :
    b6s2_05b_odBoxOk 2
      ⟨715, 717, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_121 :
    b6s2_05b_odBoxOk 2
      ⟨717, 719, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_122 :
    b6s2_05b_odBoxOk 2
      ⟨719, 721, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_123 :
    b6s2_05b_odBoxOk 2
      ⟨721, 723, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_124 :
    b6s2_05b_odBoxOk 2
      ⟨723, 725, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_125 :
    b6s2_05b_odBoxOk 2
      ⟨725, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_126 :
    b6s2_05b_odBoxOk 2
      ⟨727, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_127 :
    b6s2_05b_odBoxOk 2
      ⟨729, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_128 :
    b6s2_05b_odBoxOk 2
      ⟨731, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_129 :
    b6s2_05b_odBoxOk 2
      ⟨733, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_130 :
    b6s2_05b_odBoxOk 2
      ⟨735, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_131 :
    b6s2_05b_odBoxOk 2
      ⟨737, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_132 :
    b6s2_05b_odBoxOk 2
      ⟨739, 741, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_133 :
    b6s2_05b_odBoxOk 2
      ⟨741, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_134 :
    b6s2_05b_odBoxOk 2
      ⟨743, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_135 :
    b6s2_05b_odBoxOk 2
      ⟨745, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_136 :
    b6s2_05b_odBoxOk 2
      ⟨747, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_137 :
    b6s2_05b_odBoxOk 2
      ⟨749, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_138 :
    b6s2_05b_odBoxOk 2
      ⟨751, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_139 :
    b6s2_05b_odBoxOk 2
      ⟨753, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_140 :
    b6s2_05b_odBoxOk 2
      ⟨755, 759, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_141 :
    b6s2_05b_odBoxOk 2
      ⟨759, 763, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_142 :
    b6s2_05b_odBoxOk 2
      ⟨763, 767, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_143 :
    b6s2_05b_odBoxOk 2
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_144 :
    b6s2_05b_odBoxOk 2
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_145 :
    b6s2_05b_odBoxOk 2
      ⟨775, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_146 :
    b6s2_05b_odBoxOk 2
      ⟨779, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_147 :
    b6s2_05b_odBoxOk 2
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_148 :
    b6s2_05b_odBoxOk 2
      ⟨787, 791, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_149 :
    b6s2_05b_odBoxOk 2
      ⟨791, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_150 :
    b6s2_05b_odBoxOk 2
      ⟨795, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_151 :
    b6s2_05b_odBoxOk 2
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_152 :
    b6s2_05b_odBoxOk 2
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_153 :
    b6s2_05b_odBoxOk 2
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_154 :
    b6s2_05b_odBoxOk 2
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_155 :
    b6s2_05b_odBoxOk 2
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_156 :
    b6s2_05b_odBoxOk 2
      ⟨819, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_157 :
    b6s2_05b_odBoxOk 2
      ⟨823, 827, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_158 :
    b6s2_05b_odBoxOk 2
      ⟨827, 831, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_159 :
    b6s2_05b_odBoxOk 2
      ⟨831, 835, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_160 :
    b6s2_05b_odBoxOk 2
      ⟨835, 843, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_161 :
    b6s2_05b_odBoxOk 2
      ⟨843, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_162 :
    b6s2_05b_odBoxOk 2
      ⟨851, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_163 :
    b6s2_05b_odBoxOk 2
      ⟨859, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_164 :
    b6s2_05b_odBoxOk 2
      ⟨867, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_165 :
    b6s2_05b_odBoxOk 2
      ⟨875, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_166 :
    b6s2_05b_odBoxOk 2
      ⟨883, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_167 :
    b6s2_05b_odBoxOk 2
      ⟨891, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_168 :
    b6s2_05b_odBoxOk 2
      ⟨899, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_169 :
    b6s2_05b_odBoxOk 2
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_170 :
    b6s2_05b_odBoxOk 2
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_171 :
    b6s2_05b_odBoxOk 2
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_172 :
    b6s2_05b_odBoxOk 2
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_173 :
    b6s2_05b_odBoxOk 2
      ⟨939, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_174 :
    b6s2_05b_odBoxOk 2
      ⟨947, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_175 :
    b6s2_05b_odBoxOk 2
      ⟨955, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_176 :
    b6s2_05b_odBoxOk 2
      ⟨963, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_177 :
    b6s2_05b_odBoxOk 2
      ⟨971, 979, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_178 :
    b6s2_05b_odBoxOk 2
      ⟨979, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_179 :
    b6s2_05b_odBoxOk 2
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_180 :
    b6s2_05b_odBoxOk 2
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_181 :
    b6s2_05b_odBoxOk 2
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_182 :
    b6s2_05b_odBoxOk 2
      ⟨1011, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_183 :
    b6s2_05b_odBoxOk 2
      ⟨1019, 1027, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_184 :
    b6s2_05b_odBoxOk 2
      ⟨1027, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_185 :
    b6s2_05b_odBoxOk 2
      ⟨1043, 1059, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_186 :
    b6s2_05b_odBoxOk 2
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_187 :
    b6s2_05b_odBoxOk 2
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_188 :
    b6s2_05b_odBoxOk 2
      ⟨1091, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_189 :
    b6s2_05b_odBoxOk 2
      ⟨1107, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_190 :
    b6s2_05b_odBoxOk 2
      ⟨1123, 1139, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_191 :
    b6s2_05b_odBoxOk 2
      ⟨1139, 1155, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_192 :
    b6s2_05b_odBoxOk 2
      ⟨1155, 1171, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_193 :
    b6s2_05b_odBoxOk 2
      ⟨1171, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_194 :
    b6s2_05b_odBoxOk 2
      ⟨1187, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_195 :
    b6s2_05b_odBoxOk 2
      ⟨1203, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_196 :
    b6s2_05b_odBoxOk 2
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_197 :
    b6s2_05b_odBoxOk 2
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_198 :
    b6s2_05b_odBoxOk 2
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_199 :
    b6s2_05b_odBoxOk 2
      ⟨1267, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_200 :
    b6s2_05b_odBoxOk 2
      ⟨1283, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_201 :
    b6s2_05b_odBoxOk 2
      ⟨1299, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_202 :
    b6s2_05b_odBoxOk 2
      ⟨1315, 1331, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_203 :
    b6s2_05b_odBoxOk 2
      ⟨1331, 1347, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_204 :
    b6s2_05b_odBoxOk 2
      ⟨1347, 1363, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_205 :
    b6s2_05b_odBoxOk 2
      ⟨1363, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_206 :
    b6s2_05b_odBoxOk 2
      ⟨1395, 1427, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_207 :
    b6s2_05b_odBoxOk 2
      ⟨1427, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_208 :
    b6s2_05b_odBoxOk 2
      ⟨1459, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_209 :
    b6s2_05b_odBoxOk 2
      ⟨1491, 1523, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_210 :
    b6s2_05b_odBoxOk 2
      ⟨1523, 1555, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_211 :
    b6s2_05b_odBoxOk 2
      ⟨1555, 1587, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_212 :
    b6s2_05b_odBoxOk 2
      ⟨1587, 1619, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_213 :
    b6s2_05b_odBoxOk 2
      ⟨1619, 1651, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_214 :
    b6s2_05b_odBoxOk 2
      ⟨1651, 1683, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_215 :
    b6s2_05b_odBoxOk 2
      ⟨1683, 1715, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_216 :
    b6s2_05b_odBoxOk 2
      ⟨1715, 1747, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_217 :
    b6s2_05b_odBoxOk 2
      ⟨1747, 1779, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_218 :
    b6s2_05b_odBoxOk 2
      ⟨1779, 1811, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_219 :
    b6s2_05b_odBoxOk 2
      ⟨1811, 1843, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_220 :
    b6s2_05b_odBoxOk 2
      ⟨1843, 1875, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_221 :
    b6s2_05b_odBoxOk 2
      ⟨1875, 1907, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_222 :
    b6s2_05b_odBoxOk 2
      ⟨1907, 1971, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_223 :
    b6s2_05b_odBoxOk 2
      ⟨1971, 2035, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_224 :
    b6s2_05b_odBoxOk 2
      ⟨2035, 2099, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_225 :
    b6s2_05b_odBoxOk 2
      ⟨2099, 2163, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_226 :
    b6s2_05b_odBoxOk 2
      ⟨2163, 2227, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_227 :
    b6s2_05b_odBoxOk 2
      ⟨2227, 2291, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_228 :
    b6s2_05b_odBoxOk 2
      ⟨2291, 2355, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_229 :
    b6s2_05b_odBoxOk 2
      ⟨2355, 2419, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_230 :
    b6s2_05b_odBoxOk 2
      ⟨2419, 2483, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_231 :
    b6s2_05b_odBoxOk 2
      ⟨2483, 2547, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_232 :
    b6s2_05b_odBoxOk 2
      ⟨2547, 2611, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_233 :
    b6s2_05b_odBoxOk 2
      ⟨2611, 2675, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_234 :
    b6s2_05b_odBoxOk 2
      ⟨2675, 2739, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_235 :
    b6s2_05b_odBoxOk 2
      ⟨2739, 2803, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_236 :
    b6s2_05b_odBoxOk 2
      ⟨2803, 2867, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_237 :
    b6s2_05b_odBoxOk 2
      ⟨2867, 2995, 128, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_238 :
    b6s2_05b_odBoxOk 2
      ⟨2995, 3123, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_239 :
    b6s2_05b_odBoxOk 2
      ⟨3123, 3251, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_240 :
    b6s2_05b_odBoxOk 2
      ⟨3251, 3379, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_241 :
    b6s2_05b_odBoxOk 2
      ⟨3379, 3507, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_242 :
    b6s2_05b_odBoxOk 2
      ⟨3507, 3635, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_243 :
    b6s2_05b_odBoxOk 2
      ⟨3635, 3763, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_244 :
    b6s2_05b_odBoxOk 2
      ⟨3763, 3891, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_245 :
    b6s2_05b_odBoxOk 2
      ⟨3891, 4019, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_246 :
    b6s2_05b_odBoxOk 2
      ⟨4019, 4147, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_247 :
    b6s2_05b_odBoxOk 2
      ⟨4147, 4275, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_248 :
    b6s2_05b_odBoxOk 2
      ⟨4275, 4403, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_249 :
    b6s2_05b_odBoxOk 2
      ⟨4403, 4531, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_250 :
    b6s2_05b_odBoxOk 2
      ⟨4531, 4659, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_251 :
    b6s2_05b_odBoxOk 2
      ⟨4659, 4787, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_252 :
    b6s2_05b_odBoxOk 2
      ⟨4787, 5043, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_253 :
    b6s2_05b_odBoxOk 2
      ⟨5043, 5299, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_254 :
    b6s2_05b_odBoxOk 2
      ⟨5299, 5555, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_255 :
    b6s2_05b_odBoxOk 2
      ⟨5555, 5811, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_256 :
    b6s2_05b_odBoxOk 2
      ⟨11622, 11955, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_257 :
    b6s2_05b_odBoxOk 2
      ⟨11955, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_05b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      557 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      3 1 (b6s2_05b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_59 <|
  hr
private theorem b6s2_05b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      715 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      557 128 (b6s2_05b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_119 <|
  hr
private theorem b6s2_05b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      995 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      715 128 (b6s2_05b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_179 <|
  hr
private theorem b6s2_05b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      3251 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      995 128 (b6s2_05b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_239 <|
  hr
private theorem b6s2_05b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      3251 128 b6s2_05b_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_05b_od2_257 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_05b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_05b_pPos b6s2_05b_pNeg b6s2_05b_pPosCol b6s2_05b_pNegCol
      10361 10368 27890 27900 20000 2
      48 1
      3 1 b6s2_05b_od2_boxes = true :=
  b6s2_05b_od2_ok_s0 <|
  b6s2_05b_od2_ok_s1 <|
  b6s2_05b_od2_ok_s2 <|
  b6s2_05b_od2_ok_s3 <|
  b6s2_05b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
