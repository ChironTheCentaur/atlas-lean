/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo02aCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.3425,1.344375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bblo_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_02a_ev6_0 :
    m7bblo_02a_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_1 :
    m7bblo_02a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_2 :
    m7bblo_02a_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_3 :
    m7bblo_02a_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_4 :
    m7bblo_02a_evBoxOk 6 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_5 :
    m7bblo_02a_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_6 :
    m7bblo_02a_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_7 :
    m7bblo_02a_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_8 :
    m7bblo_02a_evBoxOk 6 ⟨461, 463, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_9 :
    m7bblo_02a_evBoxOk 6 ⟨463, 465, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_10 :
    m7bblo_02a_evBoxOk 6 ⟨465, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_11 :
    m7bblo_02a_evBoxOk 6 ⟨469, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_12 :
    m7bblo_02a_evBoxOk 6 ⟨473, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_13 :
    m7bblo_02a_evBoxOk 6 ⟨477, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_14 :
    m7bblo_02a_evBoxOk 6 ⟨481, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_15 :
    m7bblo_02a_evBoxOk 6 ⟨485, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_16 :
    m7bblo_02a_evBoxOk 6 ⟨489, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_17 :
    m7bblo_02a_evBoxOk 6 ⟨493, 497, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_18 :
    m7bblo_02a_evBoxOk 6 ⟨497, 501, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_19 :
    m7bblo_02a_evBoxOk 6 ⟨501, 505, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_20 :
    m7bblo_02a_evBoxOk 6 ⟨505, 509, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_21 :
    m7bblo_02a_evBoxOk 6 ⟨509, 513, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_22 :
    m7bblo_02a_evBoxOk 6 ⟨513, 517, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_23 :
    m7bblo_02a_evBoxOk 6 ⟨517, 521, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_24 :
    m7bblo_02a_evBoxOk 6 ⟨521, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_25 :
    m7bblo_02a_evBoxOk 6 ⟨525, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_26 :
    m7bblo_02a_evBoxOk 6 ⟨529, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_27 :
    m7bblo_02a_evBoxOk 6 ⟨533, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_28 :
    m7bblo_02a_evBoxOk 6 ⟨537, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_29 :
    m7bblo_02a_evBoxOk 6 ⟨541, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_30 :
    m7bblo_02a_evBoxOk 6 ⟨545, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_31 :
    m7bblo_02a_evBoxOk 6 ⟨549, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_32 :
    m7bblo_02a_evBoxOk 6 ⟨553, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_33 :
    m7bblo_02a_evBoxOk 6 ⟨557, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_34 :
    m7bblo_02a_evBoxOk 6 ⟨561, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_35 :
    m7bblo_02a_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_36 :
    m7bblo_02a_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_37 :
    m7bblo_02a_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_38 :
    m7bblo_02a_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_39 :
    m7bblo_02a_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_40 :
    m7bblo_02a_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_41 :
    m7bblo_02a_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_42 :
    m7bblo_02a_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_43 :
    m7bblo_02a_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_44 :
    m7bblo_02a_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_45 :
    m7bblo_02a_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_46 :
    m7bblo_02a_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_47 :
    m7bblo_02a_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_48 :
    m7bblo_02a_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_49 :
    m7bblo_02a_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_50 :
    m7bblo_02a_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_51 :
    m7bblo_02a_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_52 :
    m7bblo_02a_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_53 :
    m7bblo_02a_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_54 :
    m7bblo_02a_evBoxOk 6 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_55 :
    m7bblo_02a_evBoxOk 6 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_56 :
    m7bblo_02a_evBoxOk 6 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_57 :
    m7bblo_02a_evBoxOk 6 ⟨609, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_58 :
    m7bblo_02a_evBoxOk 6 ⟨611, 613, 64, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_59 :
    m7bblo_02a_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_60 :
    m7bblo_02a_evBoxOk 6 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_61 :
    m7bblo_02a_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_62 :
    m7bblo_02a_evBoxOk 6 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_63 :
    m7bblo_02a_evBoxOk 6 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_64 :
    m7bblo_02a_evBoxOk 6 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_65 :
    m7bblo_02a_evBoxOk 6 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_66 :
    m7bblo_02a_evBoxOk 6 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_67 :
    m7bblo_02a_evBoxOk 6 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_68 :
    m7bblo_02a_evBoxOk 6 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_69 :
    m7bblo_02a_evBoxOk 6 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_70 :
    m7bblo_02a_evBoxOk 6 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_71 :
    m7bblo_02a_evBoxOk 6 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_72 :
    m7bblo_02a_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_73 :
    m7bblo_02a_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_74 :
    m7bblo_02a_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_75 :
    m7bblo_02a_evBoxOk 6 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_76 :
    m7bblo_02a_evBoxOk 6 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_77 :
    m7bblo_02a_evBoxOk 6 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_78 :
    m7bblo_02a_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_79 :
    m7bblo_02a_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_80 :
    m7bblo_02a_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_81 :
    m7bblo_02a_evBoxOk 6 ⟨635, 637, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_82 :
    m7bblo_02a_evBoxOk 6 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_83 :
    m7bblo_02a_evBoxOk 6 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_84 :
    m7bblo_02a_evBoxOk 6 ⟨641, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_85 :
    m7bblo_02a_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_86 :
    m7bblo_02a_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_87 :
    m7bblo_02a_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_88 :
    m7bblo_02a_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_89 :
    m7bblo_02a_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_90 :
    m7bblo_02a_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_91 :
    m7bblo_02a_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_92 :
    m7bblo_02a_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_93 :
    m7bblo_02a_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_94 :
    m7bblo_02a_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_95 :
    m7bblo_02a_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_96 :
    m7bblo_02a_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_97 :
    m7bblo_02a_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_98 :
    m7bblo_02a_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_99 :
    m7bblo_02a_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_100 :
    m7bblo_02a_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_101 :
    m7bblo_02a_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_102 :
    m7bblo_02a_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_103 :
    m7bblo_02a_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_104 :
    m7bblo_02a_evBoxOk 6 ⟨681, 683, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_105 :
    m7bblo_02a_evBoxOk 6 ⟨683, 685, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_106 :
    m7bblo_02a_evBoxOk 6 ⟨685, 689, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_107 :
    m7bblo_02a_evBoxOk 6 ⟨689, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_108 :
    m7bblo_02a_evBoxOk 6 ⟨693, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_109 :
    m7bblo_02a_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_110 :
    m7bblo_02a_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_111 :
    m7bblo_02a_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_112 :
    m7bblo_02a_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_113 :
    m7bblo_02a_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_114 :
    m7bblo_02a_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_115 :
    m7bblo_02a_evBoxOk 6 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_116 :
    m7bblo_02a_evBoxOk 6 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_117 :
    m7bblo_02a_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_118 :
    m7bblo_02a_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_119 :
    m7bblo_02a_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_120 :
    m7bblo_02a_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_121 :
    m7bblo_02a_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_122 :
    m7bblo_02a_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_123 :
    m7bblo_02a_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_124 :
    m7bblo_02a_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_125 :
    m7bblo_02a_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_126 :
    m7bblo_02a_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_127 :
    m7bblo_02a_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_128 :
    m7bblo_02a_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_129 :
    m7bblo_02a_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_130 :
    m7bblo_02a_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_131 :
    m7bblo_02a_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_132 :
    m7bblo_02a_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_133 :
    m7bblo_02a_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_134 :
    m7bblo_02a_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_135 :
    m7bblo_02a_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_136 :
    m7bblo_02a_evBoxOk 6 ⟨805, 813, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_137 :
    m7bblo_02a_evBoxOk 6 ⟨813, 821, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_138 :
    m7bblo_02a_evBoxOk 6 ⟨821, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_139 :
    m7bblo_02a_evBoxOk 6 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_140 :
    m7bblo_02a_evBoxOk 6 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_141 :
    m7bblo_02a_evBoxOk 6 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_142 :
    m7bblo_02a_evBoxOk 6 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_143 :
    m7bblo_02a_evBoxOk 6 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_144 :
    m7bblo_02a_evBoxOk 6 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_145 :
    m7bblo_02a_evBoxOk 6 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_146 :
    m7bblo_02a_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_147 :
    m7bblo_02a_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_148 :
    m7bblo_02a_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_149 :
    m7bblo_02a_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_150 :
    m7bblo_02a_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_151 :
    m7bblo_02a_evBoxOk 6 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_152 :
    m7bblo_02a_evBoxOk 6 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_153 :
    m7bblo_02a_evBoxOk 6 ⟨941, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_154 :
    m7bblo_02a_evBoxOk 6 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_155 :
    m7bblo_02a_evBoxOk 6 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_156 :
    m7bblo_02a_evBoxOk 6 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_157 :
    m7bblo_02a_evBoxOk 6 ⟨973, 981, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_158 :
    m7bblo_02a_evBoxOk 6 ⟨981, 989, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_159 :
    m7bblo_02a_evBoxOk 6 ⟨989, 1005, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_160 :
    m7bblo_02a_evBoxOk 6 ⟨1005, 1021, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_161 :
    m7bblo_02a_evBoxOk 6 ⟨1021, 1037, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_162 :
    m7bblo_02a_evBoxOk 6 ⟨1037, 1053, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_163 :
    m7bblo_02a_evBoxOk 6 ⟨1053, 1069, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_164 :
    m7bblo_02a_evBoxOk 6 ⟨1069, 1085, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_165 :
    m7bblo_02a_evBoxOk 6 ⟨1085, 1101, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_166 :
    m7bblo_02a_evBoxOk 6 ⟨1101, 1117, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_167 :
    m7bblo_02a_evBoxOk 6 ⟨1117, 1133, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_168 :
    m7bblo_02a_evBoxOk 6 ⟨1133, 1149, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_169 :
    m7bblo_02a_evBoxOk 6 ⟨1149, 1165, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_170 :
    m7bblo_02a_evBoxOk 6 ⟨1165, 1181, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_171 :
    m7bblo_02a_evBoxOk 6 ⟨1181, 1197, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_172 :
    m7bblo_02a_evBoxOk 6 ⟨1197, 1213, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_173 :
    m7bblo_02a_evBoxOk 6 ⟨1213, 1229, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_174 :
    m7bblo_02a_evBoxOk 6 ⟨1229, 1245, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_175 :
    m7bblo_02a_evBoxOk 6 ⟨1245, 1261, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_176 :
    m7bblo_02a_evBoxOk 6 ⟨1261, 1293, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_177 :
    m7bblo_02a_evBoxOk 6 ⟨1293, 1325, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_178 :
    m7bblo_02a_evBoxOk 6 ⟨1325, 1357, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_179 :
    m7bblo_02a_evBoxOk 6 ⟨1357, 1389, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_180 :
    m7bblo_02a_evBoxOk 6 ⟨1389, 1421, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_181 :
    m7bblo_02a_evBoxOk 6 ⟨1421, 1453, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_182 :
    m7bblo_02a_evBoxOk 6 ⟨1453, 1485, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_183 :
    m7bblo_02a_evBoxOk 6 ⟨1485, 1517, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_184 :
    m7bblo_02a_evBoxOk 6 ⟨1517, 1549, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_185 :
    m7bblo_02a_evBoxOk 6 ⟨1549, 1581, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_186 :
    m7bblo_02a_evBoxOk 6 ⟨1581, 1613, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_187 :
    m7bblo_02a_evBoxOk 6 ⟨1613, 1645, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_188 :
    m7bblo_02a_evBoxOk 6 ⟨1645, 1677, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_189 :
    m7bblo_02a_evBoxOk 6 ⟨1677, 1709, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_190 :
    m7bblo_02a_evBoxOk 6 ⟨1709, 1741, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_191 :
    m7bblo_02a_evBoxOk 6 ⟨1741, 1773, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_192 :
    m7bblo_02a_evBoxOk 6 ⟨1773, 1805, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_193 :
    m7bblo_02a_evBoxOk 6 ⟨1805, 1869, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_194 :
    m7bblo_02a_evBoxOk 6 ⟨1869, 1933, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_195 :
    m7bblo_02a_evBoxOk 6 ⟨1933, 1997, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_196 :
    m7bblo_02a_evBoxOk 6 ⟨1997, 2061, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_197 :
    m7bblo_02a_evBoxOk 6 ⟨2061, 2125, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_198 :
    m7bblo_02a_evBoxOk 6 ⟨2125, 2189, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_199 :
    m7bblo_02a_evBoxOk 6 ⟨2189, 2253, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_200 :
    m7bblo_02a_evBoxOk 6 ⟨2253, 2317, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_201 :
    m7bblo_02a_evBoxOk 6 ⟨2317, 2381, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_202 :
    m7bblo_02a_evBoxOk 6 ⟨2381, 2445, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_203 :
    m7bblo_02a_evBoxOk 6 ⟨2445, 2509, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_204 :
    m7bblo_02a_evBoxOk 6 ⟨2509, 2573, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_205 :
    m7bblo_02a_evBoxOk 6 ⟨2573, 2637, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_206 :
    m7bblo_02a_evBoxOk 6 ⟨2637, 2701, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_207 :
    m7bblo_02a_evBoxOk 6 ⟨2701, 2765, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_208 :
    m7bblo_02a_evBoxOk 6 ⟨2765, 2829, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_209 :
    m7bblo_02a_evBoxOk 6 ⟨2829, 2893, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_210 :
    m7bblo_02a_evBoxOk 6 ⟨2893, 2957, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_211 :
    m7bblo_02a_evBoxOk 6 ⟨2957, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_02a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      614 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      7 1 (m7bblo_02a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_59 <|
  hr
private theorem m7bblo_02a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      741 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      614 64 (m7bblo_02a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_119 <|
  hr
private theorem m7bblo_02a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      1389 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      741 64 (m7bblo_02a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_179 <|
  hr
private theorem m7bblo_02a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      1389 64 m7bblo_02a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_02a_ev6_211 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_02a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_02a_m11 m7bblo_02a_m12 m7bblo_02a_m22
      m7bblo_02a_m11Col m7bblo_02a_m12Col m7bblo_02a_m22Col
      m7bblo_02a_hsI m7bblo_02a_hσI m7bblo_02a_heI
      6 48 1
      7 1 m7bblo_02a_ev6_boxes = true :=
  m7bblo_02a_ev6_ok_s0 <|
  m7bblo_02a_ev6_ok_s1 <|
  m7bblo_02a_ev6_ok_s2 <|
  m7bblo_02a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
