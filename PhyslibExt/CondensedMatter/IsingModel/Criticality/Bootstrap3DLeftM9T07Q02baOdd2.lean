/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.51675]x[1.3975,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t07q_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02ba_od2_0 :
    m9t07q_02ba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_1 :
    m9t07q_02ba_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_2 :
    m9t07q_02ba_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_3 :
    m9t07q_02ba_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_4 :
    m9t07q_02ba_odBoxOk 2
      ⟨54, 55, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_5 :
    m9t07q_02ba_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_6 :
    m9t07q_02ba_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_7 :
    m9t07q_02ba_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_8 :
    m9t07q_02ba_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_9 :
    m9t07q_02ba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_10 :
    m9t07q_02ba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_11 :
    m9t07q_02ba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_12 :
    m9t07q_02ba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_13 :
    m9t07q_02ba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_14 :
    m9t07q_02ba_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_15 :
    m9t07q_02ba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_16 :
    m9t07q_02ba_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_17 :
    m9t07q_02ba_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_18 :
    m9t07q_02ba_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_19 :
    m9t07q_02ba_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_20 :
    m9t07q_02ba_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_21 :
    m9t07q_02ba_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_22 :
    m9t07q_02ba_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_23 :
    m9t07q_02ba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_24 :
    m9t07q_02ba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_25 :
    m9t07q_02ba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_26 :
    m9t07q_02ba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_27 :
    m9t07q_02ba_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_28 :
    m9t07q_02ba_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_29 :
    m9t07q_02ba_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_30 :
    m9t07q_02ba_odBoxOk 2
      ⟨261, 262, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_31 :
    m9t07q_02ba_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_32 :
    m9t07q_02ba_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_33 :
    m9t07q_02ba_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_34 :
    m9t07q_02ba_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_35 :
    m9t07q_02ba_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_36 :
    m9t07q_02ba_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_37 :
    m9t07q_02ba_odBoxOk 2
      ⟨531, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_38 :
    m9t07q_02ba_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_39 :
    m9t07q_02ba_odBoxOk 2
      ⟨535, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_40 :
    m9t07q_02ba_odBoxOk 2
      ⟨537, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_41 :
    m9t07q_02ba_odBoxOk 2
      ⟨539, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_42 :
    m9t07q_02ba_odBoxOk 2
      ⟨541, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_43 :
    m9t07q_02ba_odBoxOk 2
      ⟨543, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_44 :
    m9t07q_02ba_odBoxOk 2
      ⟨545, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_45 :
    m9t07q_02ba_odBoxOk 2
      ⟨547, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_46 :
    m9t07q_02ba_odBoxOk 2
      ⟨549, 551, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_47 :
    m9t07q_02ba_odBoxOk 2
      ⟨551, 553, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_48 :
    m9t07q_02ba_odBoxOk 2
      ⟨553, 555, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_49 :
    m9t07q_02ba_odBoxOk 2
      ⟨555, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_50 :
    m9t07q_02ba_odBoxOk 2
      ⟨559, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_51 :
    m9t07q_02ba_odBoxOk 2
      ⟨563, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_52 :
    m9t07q_02ba_odBoxOk 2
      ⟨567, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_53 :
    m9t07q_02ba_odBoxOk 2
      ⟨571, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_54 :
    m9t07q_02ba_odBoxOk 2
      ⟨575, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_55 :
    m9t07q_02ba_odBoxOk 2
      ⟨579, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_56 :
    m9t07q_02ba_odBoxOk 2
      ⟨583, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_57 :
    m9t07q_02ba_odBoxOk 2
      ⟨587, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_58 :
    m9t07q_02ba_odBoxOk 2
      ⟨591, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_59 :
    m9t07q_02ba_odBoxOk 2
      ⟨595, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_60 :
    m9t07q_02ba_odBoxOk 2
      ⟨599, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_61 :
    m9t07q_02ba_odBoxOk 2
      ⟨603, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_62 :
    m9t07q_02ba_odBoxOk 2
      ⟨607, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_63 :
    m9t07q_02ba_odBoxOk 2
      ⟨611, 615, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_64 :
    m9t07q_02ba_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_65 :
    m9t07q_02ba_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_66 :
    m9t07q_02ba_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_67 :
    m9t07q_02ba_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_68 :
    m9t07q_02ba_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_69 :
    m9t07q_02ba_odBoxOk 2
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_70 :
    m9t07q_02ba_odBoxOk 2
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_71 :
    m9t07q_02ba_odBoxOk 2
      ⟨643, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_72 :
    m9t07q_02ba_odBoxOk 2
      ⟨647, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_73 :
    m9t07q_02ba_odBoxOk 2
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_74 :
    m9t07q_02ba_odBoxOk 2
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_75 :
    m9t07q_02ba_odBoxOk 2
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_76 :
    m9t07q_02ba_odBoxOk 2
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_77 :
    m9t07q_02ba_odBoxOk 2
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_78 :
    m9t07q_02ba_odBoxOk 2
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_79 :
    m9t07q_02ba_odBoxOk 2
      ⟨675, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_80 :
    m9t07q_02ba_odBoxOk 2
      ⟨679, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_81 :
    m9t07q_02ba_odBoxOk 2
      ⟨683, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_82 :
    m9t07q_02ba_odBoxOk 2
      ⟨687, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_83 :
    m9t07q_02ba_odBoxOk 2
      ⟨691, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_84 :
    m9t07q_02ba_odBoxOk 2
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_85 :
    m9t07q_02ba_odBoxOk 2
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_86 :
    m9t07q_02ba_odBoxOk 2
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_87 :
    m9t07q_02ba_odBoxOk 2
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_88 :
    m9t07q_02ba_odBoxOk 2
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_89 :
    m9t07q_02ba_odBoxOk 2
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_90 :
    m9t07q_02ba_odBoxOk 2
      ⟨705, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_91 :
    m9t07q_02ba_odBoxOk 2
      ⟨707, 709, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_92 :
    m9t07q_02ba_odBoxOk 2
      ⟨709, 711, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_93 :
    m9t07q_02ba_odBoxOk 2
      ⟨711, 713, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_94 :
    m9t07q_02ba_odBoxOk 2
      ⟨713, 715, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_95 :
    m9t07q_02ba_odBoxOk 2
      ⟨715, 717, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_96 :
    m9t07q_02ba_odBoxOk 2
      ⟨717, 719, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_97 :
    m9t07q_02ba_odBoxOk 2
      ⟨719, 721, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_98 :
    m9t07q_02ba_odBoxOk 2
      ⟨721, 723, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_99 :
    m9t07q_02ba_odBoxOk 2
      ⟨723, 725, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_100 :
    m9t07q_02ba_odBoxOk 2
      ⟨725, 727, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_101 :
    m9t07q_02ba_odBoxOk 2
      ⟨727, 729, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_102 :
    m9t07q_02ba_odBoxOk 2
      ⟨729, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_103 :
    m9t07q_02ba_odBoxOk 2
      ⟨731, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_104 :
    m9t07q_02ba_odBoxOk 2
      ⟨733, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_105 :
    m9t07q_02ba_odBoxOk 2
      ⟨735, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_106 :
    m9t07q_02ba_odBoxOk 2
      ⟨737, 739, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_107 :
    m9t07q_02ba_odBoxOk 2
      ⟨739, 741, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_108 :
    m9t07q_02ba_odBoxOk 2
      ⟨741, 743, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_109 :
    m9t07q_02ba_odBoxOk 2
      ⟨743, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_110 :
    m9t07q_02ba_odBoxOk 2
      ⟨745, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_111 :
    m9t07q_02ba_odBoxOk 2
      ⟨747, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_112 :
    m9t07q_02ba_odBoxOk 2
      ⟨749, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_113 :
    m9t07q_02ba_odBoxOk 2
      ⟨751, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_114 :
    m9t07q_02ba_odBoxOk 2
      ⟨753, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_115 :
    m9t07q_02ba_odBoxOk 2
      ⟨755, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_116 :
    m9t07q_02ba_odBoxOk 2
      ⟨757, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_117 :
    m9t07q_02ba_odBoxOk 2
      ⟨761, 765, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_118 :
    m9t07q_02ba_odBoxOk 2
      ⟨765, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_119 :
    m9t07q_02ba_odBoxOk 2
      ⟨769, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_120 :
    m9t07q_02ba_odBoxOk 2
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_121 :
    m9t07q_02ba_odBoxOk 2
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_122 :
    m9t07q_02ba_odBoxOk 2
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_123 :
    m9t07q_02ba_odBoxOk 2
      ⟨785, 789, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_124 :
    m9t07q_02ba_odBoxOk 2
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_125 :
    m9t07q_02ba_odBoxOk 2
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_126 :
    m9t07q_02ba_odBoxOk 2
      ⟨797, 801, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_127 :
    m9t07q_02ba_odBoxOk 2
      ⟨801, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_128 :
    m9t07q_02ba_odBoxOk 2
      ⟨805, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_129 :
    m9t07q_02ba_odBoxOk 2
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_130 :
    m9t07q_02ba_odBoxOk 2
      ⟨813, 821, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_131 :
    m9t07q_02ba_odBoxOk 2
      ⟨821, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_132 :
    m9t07q_02ba_odBoxOk 2
      ⟨829, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_133 :
    m9t07q_02ba_odBoxOk 2
      ⟨837, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_134 :
    m9t07q_02ba_odBoxOk 2
      ⟨845, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_135 :
    m9t07q_02ba_odBoxOk 2
      ⟨853, 861, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_136 :
    m9t07q_02ba_odBoxOk 2
      ⟨861, 869, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_137 :
    m9t07q_02ba_odBoxOk 2
      ⟨869, 877, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_138 :
    m9t07q_02ba_odBoxOk 2
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_139 :
    m9t07q_02ba_odBoxOk 2
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_140 :
    m9t07q_02ba_odBoxOk 2
      ⟨893, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_141 :
    m9t07q_02ba_odBoxOk 2
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_142 :
    m9t07q_02ba_odBoxOk 2
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_143 :
    m9t07q_02ba_odBoxOk 2
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_144 :
    m9t07q_02ba_odBoxOk 2
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_145 :
    m9t07q_02ba_odBoxOk 2
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_146 :
    m9t07q_02ba_odBoxOk 2
      ⟨941, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_147 :
    m9t07q_02ba_odBoxOk 2
      ⟨949, 957, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_148 :
    m9t07q_02ba_odBoxOk 2
      ⟨957, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_149 :
    m9t07q_02ba_odBoxOk 2
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_150 :
    m9t07q_02ba_odBoxOk 2
      ⟨973, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_151 :
    m9t07q_02ba_odBoxOk 2
      ⟨981, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_152 :
    m9t07q_02ba_odBoxOk 2
      ⟨997, 1013, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_153 :
    m9t07q_02ba_odBoxOk 2
      ⟨1013, 1029, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_154 :
    m9t07q_02ba_odBoxOk 2
      ⟨1029, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_155 :
    m9t07q_02ba_odBoxOk 2
      ⟨1045, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_156 :
    m9t07q_02ba_odBoxOk 2
      ⟨1061, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_157 :
    m9t07q_02ba_odBoxOk 2
      ⟨1077, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_158 :
    m9t07q_02ba_odBoxOk 2
      ⟨1093, 1109, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_159 :
    m9t07q_02ba_odBoxOk 2
      ⟨1109, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_160 :
    m9t07q_02ba_odBoxOk 2
      ⟨1125, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_161 :
    m9t07q_02ba_odBoxOk 2
      ⟨1141, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_162 :
    m9t07q_02ba_odBoxOk 2
      ⟨1157, 1173, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_163 :
    m9t07q_02ba_odBoxOk 2
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_164 :
    m9t07q_02ba_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_165 :
    m9t07q_02ba_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_166 :
    m9t07q_02ba_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_167 :
    m9t07q_02ba_odBoxOk 2
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_168 :
    m9t07q_02ba_odBoxOk 2
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_169 :
    m9t07q_02ba_odBoxOk 2
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_170 :
    m9t07q_02ba_odBoxOk 2
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_171 :
    m9t07q_02ba_odBoxOk 2
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_172 :
    m9t07q_02ba_odBoxOk 2
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_173 :
    m9t07q_02ba_odBoxOk 2
      ⟨1333, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_174 :
    m9t07q_02ba_odBoxOk 2
      ⟨1349, 1365, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_175 :
    m9t07q_02ba_odBoxOk 2
      ⟨1365, 1381, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_176 :
    m9t07q_02ba_odBoxOk 2
      ⟨1381, 1413, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_177 :
    m9t07q_02ba_odBoxOk 2
      ⟨1413, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_178 :
    m9t07q_02ba_odBoxOk 2
      ⟨1445, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_179 :
    m9t07q_02ba_odBoxOk 2
      ⟨1477, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_180 :
    m9t07q_02ba_odBoxOk 2
      ⟨1509, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_181 :
    m9t07q_02ba_odBoxOk 2
      ⟨1541, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_182 :
    m9t07q_02ba_odBoxOk 2
      ⟨1573, 1605, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_183 :
    m9t07q_02ba_odBoxOk 2
      ⟨1605, 1637, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_184 :
    m9t07q_02ba_odBoxOk 2
      ⟨1637, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_185 :
    m9t07q_02ba_odBoxOk 2
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_186 :
    m9t07q_02ba_odBoxOk 2
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_187 :
    m9t07q_02ba_odBoxOk 2
      ⟨1733, 1765, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_188 :
    m9t07q_02ba_odBoxOk 2
      ⟨1765, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_189 :
    m9t07q_02ba_odBoxOk 2
      ⟨1797, 1829, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_190 :
    m9t07q_02ba_odBoxOk 2
      ⟨1829, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_191 :
    m9t07q_02ba_odBoxOk 2
      ⟨1861, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_192 :
    m9t07q_02ba_odBoxOk 2
      ⟨1893, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_193 :
    m9t07q_02ba_odBoxOk 2
      ⟨1925, 1989, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_194 :
    m9t07q_02ba_odBoxOk 2
      ⟨1989, 2053, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_195 :
    m9t07q_02ba_odBoxOk 2
      ⟨2053, 2117, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_196 :
    m9t07q_02ba_odBoxOk 2
      ⟨2117, 2181, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_197 :
    m9t07q_02ba_odBoxOk 2
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_198 :
    m9t07q_02ba_odBoxOk 2
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_199 :
    m9t07q_02ba_odBoxOk 2
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_200 :
    m9t07q_02ba_odBoxOk 2
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_201 :
    m9t07q_02ba_odBoxOk 2
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_202 :
    m9t07q_02ba_odBoxOk 2
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_203 :
    m9t07q_02ba_odBoxOk 2
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_204 :
    m9t07q_02ba_odBoxOk 2
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_205 :
    m9t07q_02ba_odBoxOk 2
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_206 :
    m9t07q_02ba_odBoxOk 2
      ⟨2757, 2821, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_207 :
    m9t07q_02ba_odBoxOk 2
      ⟨2821, 2885, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_208 :
    m9t07q_02ba_odBoxOk 2
      ⟨2885, 3013, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_209 :
    m9t07q_02ba_odBoxOk 2
      ⟨3013, 3141, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_210 :
    m9t07q_02ba_odBoxOk 2
      ⟨3141, 3269, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_211 :
    m9t07q_02ba_odBoxOk 2
      ⟨3269, 3397, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_212 :
    m9t07q_02ba_odBoxOk 2
      ⟨3397, 3525, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_213 :
    m9t07q_02ba_odBoxOk 2
      ⟨3525, 3653, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_214 :
    m9t07q_02ba_odBoxOk 2
      ⟨3653, 3781, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_215 :
    m9t07q_02ba_odBoxOk 2
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_216 :
    m9t07q_02ba_odBoxOk 2
      ⟨3909, 4037, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_217 :
    m9t07q_02ba_odBoxOk 2
      ⟨4037, 4165, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_218 :
    m9t07q_02ba_odBoxOk 2
      ⟨4165, 4293, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_219 :
    m9t07q_02ba_odBoxOk 2
      ⟨4293, 4421, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_220 :
    m9t07q_02ba_odBoxOk 2
      ⟨4421, 4549, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_221 :
    m9t07q_02ba_odBoxOk 2
      ⟨4549, 4677, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_222 :
    m9t07q_02ba_odBoxOk 2
      ⟨4677, 4805, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_223 :
    m9t07q_02ba_odBoxOk 2
      ⟨4805, 5061, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_224 :
    m9t07q_02ba_odBoxOk 2
      ⟨5061, 5317, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_225 :
    m9t07q_02ba_odBoxOk 2
      ⟨5317, 5573, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_226 :
    m9t07q_02ba_odBoxOk 2
      ⟨5573, 5829, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_227 :
    m9t07q_02ba_odBoxOk 2
      ⟨5829, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      599 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      3 1 (m9t07q_02ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_59 <|
  hr
private theorem m9t07q_02ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      773 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      599 128 (m9t07q_02ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_119 <|
  hr
private theorem m9t07q_02ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      1509 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      773 128 (m9t07q_02ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_179 <|
  hr
private theorem m9t07q_02ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      1509 128 m9t07q_02ba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02ba_od2_227 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_02ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02ba_pPos m9t07q_02ba_pNeg m9t07q_02ba_pPosCol m9t07q_02ba_pNegCol
      2066 2067 5590 5592 4000 2
      48 1
      3 1 m9t07q_02ba_od2_boxes = true :=
  m9t07q_02ba_od2_ok_s0 <|
  m9t07q_02ba_od2_ok_s1 <|
  m9t07q_02ba_od2_ok_s2 <|
  m9t07q_02ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
