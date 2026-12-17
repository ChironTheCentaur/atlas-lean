/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B25aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.517]x[1.325,1.3275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8b_25a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_25a_ev6_0 :
    m8b_25a_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_1 :
    m8b_25a_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_2 :
    m8b_25a_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_3 :
    m8b_25a_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_4 :
    m8b_25a_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_5 :
    m8b_25a_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_6 :
    m8b_25a_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_7 :
    m8b_25a_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_8 :
    m8b_25a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_9 :
    m8b_25a_evBoxOk 6 ⟨457, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_10 :
    m8b_25a_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_11 :
    m8b_25a_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_12 :
    m8b_25a_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_13 :
    m8b_25a_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_14 :
    m8b_25a_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_15 :
    m8b_25a_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_16 :
    m8b_25a_evBoxOk 6 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_17 :
    m8b_25a_evBoxOk 6 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_18 :
    m8b_25a_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_19 :
    m8b_25a_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_20 :
    m8b_25a_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_21 :
    m8b_25a_evBoxOk 6 ⟨481, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_22 :
    m8b_25a_evBoxOk 6 ⟨483, 485, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_23 :
    m8b_25a_evBoxOk 6 ⟨485, 487, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_24 :
    m8b_25a_evBoxOk 6 ⟨487, 489, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_25 :
    m8b_25a_evBoxOk 6 ⟨489, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_26 :
    m8b_25a_evBoxOk 6 ⟨493, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_27 :
    m8b_25a_evBoxOk 6 ⟨497, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_28 :
    m8b_25a_evBoxOk 6 ⟨501, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_29 :
    m8b_25a_evBoxOk 6 ⟨505, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_30 :
    m8b_25a_evBoxOk 6 ⟨509, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_31 :
    m8b_25a_evBoxOk 6 ⟨513, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_32 :
    m8b_25a_evBoxOk 6 ⟨517, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_33 :
    m8b_25a_evBoxOk 6 ⟨521, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_34 :
    m8b_25a_evBoxOk 6 ⟨525, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_35 :
    m8b_25a_evBoxOk 6 ⟨529, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_36 :
    m8b_25a_evBoxOk 6 ⟨533, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_37 :
    m8b_25a_evBoxOk 6 ⟨537, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_38 :
    m8b_25a_evBoxOk 6 ⟨541, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_39 :
    m8b_25a_evBoxOk 6 ⟨545, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_40 :
    m8b_25a_evBoxOk 6 ⟨549, 553, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_41 :
    m8b_25a_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_42 :
    m8b_25a_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_43 :
    m8b_25a_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_44 :
    m8b_25a_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_45 :
    m8b_25a_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_46 :
    m8b_25a_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_47 :
    m8b_25a_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_48 :
    m8b_25a_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_49 :
    m8b_25a_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_50 :
    m8b_25a_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_51 :
    m8b_25a_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_52 :
    m8b_25a_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_53 :
    m8b_25a_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_54 :
    m8b_25a_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_55 :
    m8b_25a_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_56 :
    m8b_25a_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_57 :
    m8b_25a_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_58 :
    m8b_25a_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_59 :
    m8b_25a_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_60 :
    m8b_25a_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_61 :
    m8b_25a_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_62 :
    m8b_25a_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_63 :
    m8b_25a_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_64 :
    m8b_25a_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_65 :
    m8b_25a_evBoxOk 6 ⟨601, 603, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_66 :
    m8b_25a_evBoxOk 6 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_67 :
    m8b_25a_evBoxOk 6 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_68 :
    m8b_25a_evBoxOk 6 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_69 :
    m8b_25a_evBoxOk 6 ⟨609, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_70 :
    m8b_25a_evBoxOk 6 ⟨611, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_71 :
    m8b_25a_evBoxOk 6 ⟨613, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_72 :
    m8b_25a_evBoxOk 6 ⟨615, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_73 :
    m8b_25a_evBoxOk 6 ⟨617, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_74 :
    m8b_25a_evBoxOk 6 ⟨619, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_75 :
    m8b_25a_evBoxOk 6 ⟨621, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_76 :
    m8b_25a_evBoxOk 6 ⟨623, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_77 :
    m8b_25a_evBoxOk 6 ⟨625, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_78 :
    m8b_25a_evBoxOk 6 ⟨627, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_79 :
    m8b_25a_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_80 :
    m8b_25a_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_81 :
    m8b_25a_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_82 :
    m8b_25a_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_83 :
    m8b_25a_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_84 :
    m8b_25a_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_85 :
    m8b_25a_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_86 :
    m8b_25a_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_87 :
    m8b_25a_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_88 :
    m8b_25a_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_89 :
    m8b_25a_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_90 :
    m8b_25a_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_91 :
    m8b_25a_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_92 :
    m8b_25a_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_93 :
    m8b_25a_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_94 :
    m8b_25a_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_95 :
    m8b_25a_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_96 :
    m8b_25a_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_97 :
    m8b_25a_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_98 :
    m8b_25a_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_99 :
    m8b_25a_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_100 :
    m8b_25a_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_101 :
    m8b_25a_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_102 :
    m8b_25a_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_103 :
    m8b_25a_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_104 :
    m8b_25a_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_105 :
    m8b_25a_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_106 :
    m8b_25a_evBoxOk 6 ⟨683, 685, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_107 :
    m8b_25a_evBoxOk 6 ⟨685, 687, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_108 :
    m8b_25a_evBoxOk 6 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_109 :
    m8b_25a_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_110 :
    m8b_25a_evBoxOk 6 ⟨691, 695, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_111 :
    m8b_25a_evBoxOk 6 ⟨695, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_112 :
    m8b_25a_evBoxOk 6 ⟨699, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_113 :
    m8b_25a_evBoxOk 6 ⟨703, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_114 :
    m8b_25a_evBoxOk 6 ⟨707, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_115 :
    m8b_25a_evBoxOk 6 ⟨711, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_116 :
    m8b_25a_evBoxOk 6 ⟨715, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_117 :
    m8b_25a_evBoxOk 6 ⟨719, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_118 :
    m8b_25a_evBoxOk 6 ⟨723, 727, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_119 :
    m8b_25a_evBoxOk 6 ⟨727, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_120 :
    m8b_25a_evBoxOk 6 ⟨731, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_121 :
    m8b_25a_evBoxOk 6 ⟨735, 739, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_122 :
    m8b_25a_evBoxOk 6 ⟨739, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_123 :
    m8b_25a_evBoxOk 6 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_124 :
    m8b_25a_evBoxOk 6 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_125 :
    m8b_25a_evBoxOk 6 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_126 :
    m8b_25a_evBoxOk 6 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_127 :
    m8b_25a_evBoxOk 6 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_128 :
    m8b_25a_evBoxOk 6 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_129 :
    m8b_25a_evBoxOk 6 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_130 :
    m8b_25a_evBoxOk 6 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_131 :
    m8b_25a_evBoxOk 6 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_132 :
    m8b_25a_evBoxOk 6 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_133 :
    m8b_25a_evBoxOk 6 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_134 :
    m8b_25a_evBoxOk 6 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_135 :
    m8b_25a_evBoxOk 6 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_136 :
    m8b_25a_evBoxOk 6 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_137 :
    m8b_25a_evBoxOk 6 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_138 :
    m8b_25a_evBoxOk 6 ⟨803, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_139 :
    m8b_25a_evBoxOk 6 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_140 :
    m8b_25a_evBoxOk 6 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_141 :
    m8b_25a_evBoxOk 6 ⟨815, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_142 :
    m8b_25a_evBoxOk 6 ⟨819, 823, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_143 :
    m8b_25a_evBoxOk 6 ⟨823, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_144 :
    m8b_25a_evBoxOk 6 ⟨827, 831, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_145 :
    m8b_25a_evBoxOk 6 ⟨831, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_146 :
    m8b_25a_evBoxOk 6 ⟨835, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_147 :
    m8b_25a_evBoxOk 6 ⟨839, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_148 :
    m8b_25a_evBoxOk 6 ⟨843, 847, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_149 :
    m8b_25a_evBoxOk 6 ⟨847, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_150 :
    m8b_25a_evBoxOk 6 ⟨851, 859, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_151 :
    m8b_25a_evBoxOk 6 ⟨859, 867, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_152 :
    m8b_25a_evBoxOk 6 ⟨867, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_153 :
    m8b_25a_evBoxOk 6 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_154 :
    m8b_25a_evBoxOk 6 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_155 :
    m8b_25a_evBoxOk 6 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_156 :
    m8b_25a_evBoxOk 6 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_157 :
    m8b_25a_evBoxOk 6 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_158 :
    m8b_25a_evBoxOk 6 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_159 :
    m8b_25a_evBoxOk 6 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_160 :
    m8b_25a_evBoxOk 6 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_161 :
    m8b_25a_evBoxOk 6 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_162 :
    m8b_25a_evBoxOk 6 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_163 :
    m8b_25a_evBoxOk 6 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_164 :
    m8b_25a_evBoxOk 6 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_165 :
    m8b_25a_evBoxOk 6 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_166 :
    m8b_25a_evBoxOk 6 ⟨979, 987, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_167 :
    m8b_25a_evBoxOk 6 ⟨987, 995, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_168 :
    m8b_25a_evBoxOk 6 ⟨995, 1003, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_169 :
    m8b_25a_evBoxOk 6 ⟨1003, 1011, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_170 :
    m8b_25a_evBoxOk 6 ⟨1011, 1019, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_171 :
    m8b_25a_evBoxOk 6 ⟨1019, 1027, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_172 :
    m8b_25a_evBoxOk 6 ⟨1027, 1035, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_173 :
    m8b_25a_evBoxOk 6 ⟨1035, 1051, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_174 :
    m8b_25a_evBoxOk 6 ⟨1051, 1067, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_175 :
    m8b_25a_evBoxOk 6 ⟨1067, 1083, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_176 :
    m8b_25a_evBoxOk 6 ⟨1083, 1099, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_177 :
    m8b_25a_evBoxOk 6 ⟨1099, 1115, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_178 :
    m8b_25a_evBoxOk 6 ⟨1115, 1131, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_179 :
    m8b_25a_evBoxOk 6 ⟨1131, 1147, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_180 :
    m8b_25a_evBoxOk 6 ⟨1147, 1163, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_181 :
    m8b_25a_evBoxOk 6 ⟨1163, 1179, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_182 :
    m8b_25a_evBoxOk 6 ⟨1179, 1195, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_183 :
    m8b_25a_evBoxOk 6 ⟨1195, 1211, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_184 :
    m8b_25a_evBoxOk 6 ⟨1211, 1227, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_185 :
    m8b_25a_evBoxOk 6 ⟨1227, 1243, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_186 :
    m8b_25a_evBoxOk 6 ⟨1243, 1259, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_187 :
    m8b_25a_evBoxOk 6 ⟨1259, 1275, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_188 :
    m8b_25a_evBoxOk 6 ⟨1275, 1291, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_189 :
    m8b_25a_evBoxOk 6 ⟨1291, 1307, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_190 :
    m8b_25a_evBoxOk 6 ⟨1307, 1323, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_191 :
    m8b_25a_evBoxOk 6 ⟨1323, 1339, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_192 :
    m8b_25a_evBoxOk 6 ⟨1339, 1355, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_193 :
    m8b_25a_evBoxOk 6 ⟨1355, 1387, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_194 :
    m8b_25a_evBoxOk 6 ⟨1387, 1419, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_195 :
    m8b_25a_evBoxOk 6 ⟨1419, 1451, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_196 :
    m8b_25a_evBoxOk 6 ⟨1451, 1483, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_197 :
    m8b_25a_evBoxOk 6 ⟨1483, 1515, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_198 :
    m8b_25a_evBoxOk 6 ⟨1515, 1547, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_199 :
    m8b_25a_evBoxOk 6 ⟨1547, 1579, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_200 :
    m8b_25a_evBoxOk 6 ⟨1579, 1611, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_201 :
    m8b_25a_evBoxOk 6 ⟨1611, 1643, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_202 :
    m8b_25a_evBoxOk 6 ⟨1643, 1675, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_203 :
    m8b_25a_evBoxOk 6 ⟨1675, 1707, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_204 :
    m8b_25a_evBoxOk 6 ⟨1707, 1739, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_205 :
    m8b_25a_evBoxOk 6 ⟨1739, 1771, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_206 :
    m8b_25a_evBoxOk 6 ⟨1771, 1803, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_207 :
    m8b_25a_evBoxOk 6 ⟨1803, 1835, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_208 :
    m8b_25a_evBoxOk 6 ⟨1835, 1867, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_209 :
    m8b_25a_evBoxOk 6 ⟨1867, 1899, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_210 :
    m8b_25a_evBoxOk 6 ⟨1899, 1931, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_211 :
    m8b_25a_evBoxOk 6 ⟨1931, 1963, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_212 :
    m8b_25a_evBoxOk 6 ⟨1963, 1995, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_213 :
    m8b_25a_evBoxOk 6 ⟨1995, 2059, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_214 :
    m8b_25a_evBoxOk 6 ⟨2059, 2123, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_215 :
    m8b_25a_evBoxOk 6 ⟨2123, 2187, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_216 :
    m8b_25a_evBoxOk 6 ⟨2187, 2251, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_217 :
    m8b_25a_evBoxOk 6 ⟨2251, 2315, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_218 :
    m8b_25a_evBoxOk 6 ⟨2315, 2379, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_219 :
    m8b_25a_evBoxOk 6 ⟨2379, 2443, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_220 :
    m8b_25a_evBoxOk 6 ⟨2443, 2507, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_221 :
    m8b_25a_evBoxOk 6 ⟨2507, 2571, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_222 :
    m8b_25a_evBoxOk 6 ⟨2571, 2635, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_223 :
    m8b_25a_evBoxOk 6 ⟨2635, 2699, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_224 :
    m8b_25a_evBoxOk 6 ⟨2699, 2763, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_225 :
    m8b_25a_evBoxOk 6 ⟨2763, 2827, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_226 :
    m8b_25a_evBoxOk 6 ⟨2827, 2891, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_227 :
    m8b_25a_evBoxOk 6 ⟨2891, 2955, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_228 :
    m8b_25a_evBoxOk 6 ⟨5910, 6027, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_229 :
    m8b_25a_evBoxOk 6 ⟨6027, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_25a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      591 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      7 1 (m8b_25a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_59 <|
  hr
private theorem m8b_25a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      731 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      591 64 (m8b_25a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_119 <|
  hr
private theorem m8b_25a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      1147 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      731 64 (m8b_25a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_179 <|
  hr
private theorem m8b_25a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      1147 64 m8b_25a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_25a_ev6_229 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_25a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_25a_m11 m8b_25a_m12 m8b_25a_m22
      m8b_25a_m11Col m8b_25a_m12Col m8b_25a_m22Col
      m8b_25a_hsI m8b_25a_hσI m8b_25a_heI
      6 48 1
      7 1 m8b_25a_ev6_boxes = true :=
  m8b_25a_ev6_ok_s0 <|
  m8b_25a_ev6_ok_s1 <|
  m8b_25a_ev6_ok_s2 <|
  m8b_25a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
