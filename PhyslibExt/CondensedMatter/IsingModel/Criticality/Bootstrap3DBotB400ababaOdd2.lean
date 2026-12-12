/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_od2_0 :
    b4_00ababa_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_1 :
    b4_00ababa_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_2 :
    b4_00ababa_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_3 :
    b4_00ababa_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_4 :
    b4_00ababa_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_5 :
    b4_00ababa_odBoxOk 2
      ⟨105, 106, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_6 :
    b4_00ababa_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_7 :
    b4_00ababa_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_8 :
    b4_00ababa_odBoxOk 2
      ⟨108, 109, 32, 45, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_9 :
    b4_00ababa_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_10 :
    b4_00ababa_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_11 :
    b4_00ababa_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_12 :
    b4_00ababa_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_13 :
    b4_00ababa_odBoxOk 2
      ⟨222, 223, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_14 :
    b4_00ababa_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_15 :
    b4_00ababa_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_16 :
    b4_00ababa_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_17 :
    b4_00ababa_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_18 :
    b4_00ababa_odBoxOk 2
      ⟨451, 453, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_19 :
    b4_00ababa_odBoxOk 2
      ⟨453, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_20 :
    b4_00ababa_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_21 :
    b4_00ababa_odBoxOk 2
      ⟨457, 459, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_22 :
    b4_00ababa_odBoxOk 2
      ⟨459, 461, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_23 :
    b4_00ababa_odBoxOk 2
      ⟨461, 463, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_24 :
    b4_00ababa_odBoxOk 2
      ⟨463, 465, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_25 :
    b4_00ababa_odBoxOk 2
      ⟨465, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_26 :
    b4_00ababa_odBoxOk 2
      ⟨469, 473, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_27 :
    b4_00ababa_odBoxOk 2
      ⟨473, 477, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_28 :
    b4_00ababa_odBoxOk 2
      ⟨477, 481, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_29 :
    b4_00ababa_odBoxOk 2
      ⟨481, 485, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_30 :
    b4_00ababa_odBoxOk 2
      ⟨485, 489, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_31 :
    b4_00ababa_odBoxOk 2
      ⟨489, 493, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_32 :
    b4_00ababa_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_33 :
    b4_00ababa_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_34 :
    b4_00ababa_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_35 :
    b4_00ababa_odBoxOk 2
      ⟨505, 509, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_36 :
    b4_00ababa_odBoxOk 2
      ⟨509, 513, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_37 :
    b4_00ababa_odBoxOk 2
      ⟨513, 517, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_38 :
    b4_00ababa_odBoxOk 2
      ⟨517, 521, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_39 :
    b4_00ababa_odBoxOk 2
      ⟨521, 525, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_40 :
    b4_00ababa_odBoxOk 2
      ⟨525, 529, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_41 :
    b4_00ababa_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_42 :
    b4_00ababa_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_43 :
    b4_00ababa_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_44 :
    b4_00ababa_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_45 :
    b4_00ababa_odBoxOk 2
      ⟨545, 549, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_46 :
    b4_00ababa_odBoxOk 2
      ⟨549, 553, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_47 :
    b4_00ababa_odBoxOk 2
      ⟨553, 557, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_48 :
    b4_00ababa_odBoxOk 2
      ⟨557, 561, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_49 :
    b4_00ababa_odBoxOk 2
      ⟨561, 565, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_50 :
    b4_00ababa_odBoxOk 2
      ⟨565, 569, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_51 :
    b4_00ababa_odBoxOk 2
      ⟨569, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_52 :
    b4_00ababa_odBoxOk 2
      ⟨573, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_53 :
    b4_00ababa_odBoxOk 2
      ⟨577, 579, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_54 :
    b4_00ababa_odBoxOk 2
      ⟨579, 581, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_55 :
    b4_00ababa_odBoxOk 2
      ⟨581, 583, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_56 :
    b4_00ababa_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_57 :
    b4_00ababa_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_58 :
    b4_00ababa_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_59 :
    b4_00ababa_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_60 :
    b4_00ababa_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_61 :
    b4_00ababa_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_62 :
    b4_00ababa_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_63 :
    b4_00ababa_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_64 :
    b4_00ababa_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_65 :
    b4_00ababa_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_66 :
    b4_00ababa_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_67 :
    b4_00ababa_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_68 :
    b4_00ababa_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_69 :
    b4_00ababa_odBoxOk 2
      ⟨609, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_70 :
    b4_00ababa_odBoxOk 2
      ⟨611, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_71 :
    b4_00ababa_odBoxOk 2
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_72 :
    b4_00ababa_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_73 :
    b4_00ababa_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_74 :
    b4_00ababa_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_75 :
    b4_00ababa_odBoxOk 2
      ⟨631, 635, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_76 :
    b4_00ababa_odBoxOk 2
      ⟨635, 639, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_77 :
    b4_00ababa_odBoxOk 2
      ⟨639, 647, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_78 :
    b4_00ababa_odBoxOk 2
      ⟨647, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_79 :
    b4_00ababa_odBoxOk 2
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_80 :
    b4_00ababa_odBoxOk 2
      ⟨663, 671, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_81 :
    b4_00ababa_odBoxOk 2
      ⟨671, 679, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_82 :
    b4_00ababa_odBoxOk 2
      ⟨679, 687, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_83 :
    b4_00ababa_odBoxOk 2
      ⟨687, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_84 :
    b4_00ababa_odBoxOk 2
      ⟨695, 703, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_85 :
    b4_00ababa_odBoxOk 2
      ⟨703, 711, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_86 :
    b4_00ababa_odBoxOk 2
      ⟨711, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_87 :
    b4_00ababa_odBoxOk 2
      ⟨727, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_88 :
    b4_00ababa_odBoxOk 2
      ⟨743, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_89 :
    b4_00ababa_odBoxOk 2
      ⟨759, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_90 :
    b4_00ababa_odBoxOk 2
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_91 :
    b4_00ababa_odBoxOk 2
      ⟨791, 807, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_92 :
    b4_00ababa_odBoxOk 2
      ⟨807, 823, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_93 :
    b4_00ababa_odBoxOk 2
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_94 :
    b4_00ababa_odBoxOk 2
      ⟨839, 855, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_95 :
    b4_00ababa_odBoxOk 2
      ⟨855, 871, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_96 :
    b4_00ababa_odBoxOk 2
      ⟨871, 887, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_97 :
    b4_00ababa_odBoxOk 2
      ⟨887, 919, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_98 :
    b4_00ababa_odBoxOk 2
      ⟨919, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_99 :
    b4_00ababa_odBoxOk 2
      ⟨951, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_100 :
    b4_00ababa_odBoxOk 2
      ⟨983, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_101 :
    b4_00ababa_odBoxOk 2
      ⟨1015, 1047, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_102 :
    b4_00ababa_odBoxOk 2
      ⟨1047, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_103 :
    b4_00ababa_odBoxOk 2
      ⟨1079, 1111, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_104 :
    b4_00ababa_odBoxOk 2
      ⟨1111, 1143, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_105 :
    b4_00ababa_odBoxOk 2
      ⟨1143, 1175, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_106 :
    b4_00ababa_odBoxOk 2
      ⟨1175, 1207, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_107 :
    b4_00ababa_odBoxOk 2
      ⟨1207, 1239, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_108 :
    b4_00ababa_odBoxOk 2
      ⟨1239, 1271, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_109 :
    b4_00ababa_odBoxOk 2
      ⟨1271, 1303, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_110 :
    b4_00ababa_odBoxOk 2
      ⟨1303, 1335, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_111 :
    b4_00ababa_odBoxOk 2
      ⟨1335, 1367, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_112 :
    b4_00ababa_odBoxOk 2
      ⟨1367, 1431, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_113 :
    b4_00ababa_odBoxOk 2
      ⟨1431, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_114 :
    b4_00ababa_odBoxOk 2
      ⟨1495, 1559, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_115 :
    b4_00ababa_odBoxOk 2
      ⟨1559, 1623, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_116 :
    b4_00ababa_odBoxOk 2
      ⟨1623, 1687, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_117 :
    b4_00ababa_odBoxOk 2
      ⟨1687, 1751, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_118 :
    b4_00ababa_odBoxOk 2
      ⟨1751, 1815, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_119 :
    b4_00ababa_odBoxOk 2
      ⟨1815, 1879, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_120 :
    b4_00ababa_odBoxOk 2
      ⟨1879, 1943, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_121 :
    b4_00ababa_odBoxOk 2
      ⟨1943, 2007, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_122 :
    b4_00ababa_odBoxOk 2
      ⟨2007, 2071, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_123 :
    b4_00ababa_odBoxOk 2
      ⟨2071, 2199, 128, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_124 :
    b4_00ababa_odBoxOk 2
      ⟨2199, 2327, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_125 :
    b4_00ababa_odBoxOk 2
      ⟨2327, 2455, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_126 :
    b4_00ababa_odBoxOk 2
      ⟨2455, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_127 :
    b4_00ababa_odBoxOk 2
      ⟨2583, 2711, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_128 :
    b4_00ababa_odBoxOk 2
      ⟨2711, 2839, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_129 :
    b4_00ababa_odBoxOk 2
      ⟨2839, 2967, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_130 :
    b4_00ababa_odBoxOk 2
      ⟨2967, 3095, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_131 :
    b4_00ababa_odBoxOk 2
      ⟨3095, 3223, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_132 :
    b4_00ababa_odBoxOk 2
      ⟨3223, 3479, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_133 :
    b4_00ababa_odBoxOk 2
      ⟨3479, 3735, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_134 :
    b4_00ababa_odBoxOk 2
      ⟨3735, 3991, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_135 :
    b4_00ababa_odBoxOk 2
      ⟨3991, 4247, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_136 :
    b4_00ababa_odBoxOk 2
      ⟨4247, 4503, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_137 :
    b4_00ababa_odBoxOk 2
      ⟨4503, 4759, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_138 :
    b4_00ababa_odBoxOk 2
      ⟨4759, 5015, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_139 :
    b4_00ababa_odBoxOk 2
      ⟨5015, 5271, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_140 :
    b4_00ababa_odBoxOk 2
      ⟨5271, 5783, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_141 :
    b4_00ababa_odBoxOk 2
      ⟨5783, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      591 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      3 1 (b4_00ababa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_59 <|
  hr
private theorem b4_00ababa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      1879 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      591 128 (b4_00ababa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_119 <|
  hr
private theorem b4_00ababa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      1879 128 b4_00ababa_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od2_141 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 2
      48 1
      3 1 b4_00ababa_od2_boxes = true :=
  b4_00ababa_od2_ok_s0 <|
  b4_00ababa_od2_ok_s1 <|
  b4_00ababa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
