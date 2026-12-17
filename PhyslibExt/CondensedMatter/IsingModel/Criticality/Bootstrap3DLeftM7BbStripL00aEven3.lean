/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_ev6_0 :
    m7bbsl_00a_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_1 :
    m7bbsl_00a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_2 :
    m7bbsl_00a_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_3 :
    m7bbsl_00a_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_4 :
    m7bbsl_00a_evBoxOk 6 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_5 :
    m7bbsl_00a_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_6 :
    m7bbsl_00a_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_7 :
    m7bbsl_00a_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_8 :
    m7bbsl_00a_evBoxOk 6 ⟨461, 463, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_9 :
    m7bbsl_00a_evBoxOk 6 ⟨463, 465, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_10 :
    m7bbsl_00a_evBoxOk 6 ⟨465, 467, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_11 :
    m7bbsl_00a_evBoxOk 6 ⟨467, 469, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_12 :
    m7bbsl_00a_evBoxOk 6 ⟨469, 471, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_13 :
    m7bbsl_00a_evBoxOk 6 ⟨471, 473, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_14 :
    m7bbsl_00a_evBoxOk 6 ⟨473, 475, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_15 :
    m7bbsl_00a_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_16 :
    m7bbsl_00a_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_17 :
    m7bbsl_00a_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_18 :
    m7bbsl_00a_evBoxOk 6 ⟨481, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_19 :
    m7bbsl_00a_evBoxOk 6 ⟨483, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_20 :
    m7bbsl_00a_evBoxOk 6 ⟨485, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_21 :
    m7bbsl_00a_evBoxOk 6 ⟨487, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_22 :
    m7bbsl_00a_evBoxOk 6 ⟨489, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_23 :
    m7bbsl_00a_evBoxOk 6 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_24 :
    m7bbsl_00a_evBoxOk 6 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_25 :
    m7bbsl_00a_evBoxOk 6 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_26 :
    m7bbsl_00a_evBoxOk 6 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_27 :
    m7bbsl_00a_evBoxOk 6 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_28 :
    m7bbsl_00a_evBoxOk 6 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_29 :
    m7bbsl_00a_evBoxOk 6 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_30 :
    m7bbsl_00a_evBoxOk 6 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_31 :
    m7bbsl_00a_evBoxOk 6 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_32 :
    m7bbsl_00a_evBoxOk 6 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_33 :
    m7bbsl_00a_evBoxOk 6 ⟨511, 513, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_34 :
    m7bbsl_00a_evBoxOk 6 ⟨513, 515, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_35 :
    m7bbsl_00a_evBoxOk 6 ⟨515, 517, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_36 :
    m7bbsl_00a_evBoxOk 6 ⟨517, 519, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_37 :
    m7bbsl_00a_evBoxOk 6 ⟨519, 521, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_38 :
    m7bbsl_00a_evBoxOk 6 ⟨521, 523, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_39 :
    m7bbsl_00a_evBoxOk 6 ⟨523, 525, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_40 :
    m7bbsl_00a_evBoxOk 6 ⟨525, 527, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_41 :
    m7bbsl_00a_evBoxOk 6 ⟨527, 529, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_42 :
    m7bbsl_00a_evBoxOk 6 ⟨529, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_43 :
    m7bbsl_00a_evBoxOk 6 ⟨533, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_44 :
    m7bbsl_00a_evBoxOk 6 ⟨537, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_45 :
    m7bbsl_00a_evBoxOk 6 ⟨541, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_46 :
    m7bbsl_00a_evBoxOk 6 ⟨545, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_47 :
    m7bbsl_00a_evBoxOk 6 ⟨549, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_48 :
    m7bbsl_00a_evBoxOk 6 ⟨553, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_49 :
    m7bbsl_00a_evBoxOk 6 ⟨557, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_50 :
    m7bbsl_00a_evBoxOk 6 ⟨561, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_51 :
    m7bbsl_00a_evBoxOk 6 ⟨565, 567, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_52 :
    m7bbsl_00a_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_53 :
    m7bbsl_00a_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_54 :
    m7bbsl_00a_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_55 :
    m7bbsl_00a_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_56 :
    m7bbsl_00a_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_57 :
    m7bbsl_00a_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_58 :
    m7bbsl_00a_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_59 :
    m7bbsl_00a_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_60 :
    m7bbsl_00a_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_61 :
    m7bbsl_00a_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_62 :
    m7bbsl_00a_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_63 :
    m7bbsl_00a_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_64 :
    m7bbsl_00a_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_65 :
    m7bbsl_00a_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_66 :
    m7bbsl_00a_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_67 :
    m7bbsl_00a_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_68 :
    m7bbsl_00a_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_69 :
    m7bbsl_00a_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_70 :
    m7bbsl_00a_evBoxOk 6 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_71 :
    m7bbsl_00a_evBoxOk 6 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_72 :
    m7bbsl_00a_evBoxOk 6 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_73 :
    m7bbsl_00a_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_74 :
    m7bbsl_00a_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_75 :
    m7bbsl_00a_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_76 :
    m7bbsl_00a_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_77 :
    m7bbsl_00a_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_78 :
    m7bbsl_00a_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_79 :
    m7bbsl_00a_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_80 :
    m7bbsl_00a_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_81 :
    m7bbsl_00a_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_82 :
    m7bbsl_00a_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_83 :
    m7bbsl_00a_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_84 :
    m7bbsl_00a_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_85 :
    m7bbsl_00a_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_86 :
    m7bbsl_00a_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_87 :
    m7bbsl_00a_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_88 :
    m7bbsl_00a_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_89 :
    m7bbsl_00a_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_90 :
    m7bbsl_00a_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_91 :
    m7bbsl_00a_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_92 :
    m7bbsl_00a_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_93 :
    m7bbsl_00a_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_94 :
    m7bbsl_00a_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_95 :
    m7bbsl_00a_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_96 :
    m7bbsl_00a_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_97 :
    m7bbsl_00a_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_98 :
    m7bbsl_00a_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_99 :
    m7bbsl_00a_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_100 :
    m7bbsl_00a_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_101 :
    m7bbsl_00a_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_102 :
    m7bbsl_00a_evBoxOk 6 ⟨667, 669, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_103 :
    m7bbsl_00a_evBoxOk 6 ⟨669, 671, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_104 :
    m7bbsl_00a_evBoxOk 6 ⟨671, 673, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_105 :
    m7bbsl_00a_evBoxOk 6 ⟨673, 677, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_106 :
    m7bbsl_00a_evBoxOk 6 ⟨677, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_107 :
    m7bbsl_00a_evBoxOk 6 ⟨681, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_108 :
    m7bbsl_00a_evBoxOk 6 ⟨685, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_109 :
    m7bbsl_00a_evBoxOk 6 ⟨689, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_110 :
    m7bbsl_00a_evBoxOk 6 ⟨693, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_111 :
    m7bbsl_00a_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_112 :
    m7bbsl_00a_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_113 :
    m7bbsl_00a_evBoxOk 6 ⟨705, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_114 :
    m7bbsl_00a_evBoxOk 6 ⟨709, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_115 :
    m7bbsl_00a_evBoxOk 6 ⟨713, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_116 :
    m7bbsl_00a_evBoxOk 6 ⟨717, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_117 :
    m7bbsl_00a_evBoxOk 6 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_118 :
    m7bbsl_00a_evBoxOk 6 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_119 :
    m7bbsl_00a_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_120 :
    m7bbsl_00a_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_121 :
    m7bbsl_00a_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_122 :
    m7bbsl_00a_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_123 :
    m7bbsl_00a_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_124 :
    m7bbsl_00a_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_125 :
    m7bbsl_00a_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_126 :
    m7bbsl_00a_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_127 :
    m7bbsl_00a_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_128 :
    m7bbsl_00a_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_129 :
    m7bbsl_00a_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_130 :
    m7bbsl_00a_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_131 :
    m7bbsl_00a_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_132 :
    m7bbsl_00a_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_133 :
    m7bbsl_00a_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_134 :
    m7bbsl_00a_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_135 :
    m7bbsl_00a_evBoxOk 6 ⟨793, 801, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_136 :
    m7bbsl_00a_evBoxOk 6 ⟨801, 809, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_137 :
    m7bbsl_00a_evBoxOk 6 ⟨809, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_138 :
    m7bbsl_00a_evBoxOk 6 ⟨817, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_139 :
    m7bbsl_00a_evBoxOk 6 ⟨825, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_140 :
    m7bbsl_00a_evBoxOk 6 ⟨833, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_141 :
    m7bbsl_00a_evBoxOk 6 ⟨841, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_142 :
    m7bbsl_00a_evBoxOk 6 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_143 :
    m7bbsl_00a_evBoxOk 6 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_144 :
    m7bbsl_00a_evBoxOk 6 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_145 :
    m7bbsl_00a_evBoxOk 6 ⟨873, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_146 :
    m7bbsl_00a_evBoxOk 6 ⟨881, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_147 :
    m7bbsl_00a_evBoxOk 6 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_148 :
    m7bbsl_00a_evBoxOk 6 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_149 :
    m7bbsl_00a_evBoxOk 6 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_150 :
    m7bbsl_00a_evBoxOk 6 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_151 :
    m7bbsl_00a_evBoxOk 6 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_152 :
    m7bbsl_00a_evBoxOk 6 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_153 :
    m7bbsl_00a_evBoxOk 6 ⟨937, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_154 :
    m7bbsl_00a_evBoxOk 6 ⟨945, 953, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_155 :
    m7bbsl_00a_evBoxOk 6 ⟨953, 961, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_156 :
    m7bbsl_00a_evBoxOk 6 ⟨961, 969, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_157 :
    m7bbsl_00a_evBoxOk 6 ⟨969, 977, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_158 :
    m7bbsl_00a_evBoxOk 6 ⟨977, 985, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_159 :
    m7bbsl_00a_evBoxOk 6 ⟨985, 1001, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_160 :
    m7bbsl_00a_evBoxOk 6 ⟨1001, 1017, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_161 :
    m7bbsl_00a_evBoxOk 6 ⟨1017, 1033, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_162 :
    m7bbsl_00a_evBoxOk 6 ⟨1033, 1049, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_163 :
    m7bbsl_00a_evBoxOk 6 ⟨1049, 1065, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_164 :
    m7bbsl_00a_evBoxOk 6 ⟨1065, 1081, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_165 :
    m7bbsl_00a_evBoxOk 6 ⟨1081, 1097, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_166 :
    m7bbsl_00a_evBoxOk 6 ⟨1097, 1113, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_167 :
    m7bbsl_00a_evBoxOk 6 ⟨1113, 1129, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_168 :
    m7bbsl_00a_evBoxOk 6 ⟨1129, 1145, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_169 :
    m7bbsl_00a_evBoxOk 6 ⟨1145, 1161, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_170 :
    m7bbsl_00a_evBoxOk 6 ⟨1161, 1177, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_171 :
    m7bbsl_00a_evBoxOk 6 ⟨1177, 1193, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_172 :
    m7bbsl_00a_evBoxOk 6 ⟨1193, 1209, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_173 :
    m7bbsl_00a_evBoxOk 6 ⟨1209, 1225, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_174 :
    m7bbsl_00a_evBoxOk 6 ⟨1225, 1241, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_175 :
    m7bbsl_00a_evBoxOk 6 ⟨1241, 1257, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_176 :
    m7bbsl_00a_evBoxOk 6 ⟨1257, 1273, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_177 :
    m7bbsl_00a_evBoxOk 6 ⟨1273, 1289, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_178 :
    m7bbsl_00a_evBoxOk 6 ⟨1289, 1305, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_179 :
    m7bbsl_00a_evBoxOk 6 ⟨1305, 1337, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_180 :
    m7bbsl_00a_evBoxOk 6 ⟨1337, 1369, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_181 :
    m7bbsl_00a_evBoxOk 6 ⟨1369, 1401, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_182 :
    m7bbsl_00a_evBoxOk 6 ⟨1401, 1433, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_183 :
    m7bbsl_00a_evBoxOk 6 ⟨1433, 1465, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_184 :
    m7bbsl_00a_evBoxOk 6 ⟨1465, 1497, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_185 :
    m7bbsl_00a_evBoxOk 6 ⟨1497, 1529, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_186 :
    m7bbsl_00a_evBoxOk 6 ⟨1529, 1561, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_187 :
    m7bbsl_00a_evBoxOk 6 ⟨1561, 1593, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_188 :
    m7bbsl_00a_evBoxOk 6 ⟨1593, 1625, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_189 :
    m7bbsl_00a_evBoxOk 6 ⟨1625, 1657, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_190 :
    m7bbsl_00a_evBoxOk 6 ⟨1657, 1689, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_191 :
    m7bbsl_00a_evBoxOk 6 ⟨1689, 1721, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_192 :
    m7bbsl_00a_evBoxOk 6 ⟨1721, 1753, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_193 :
    m7bbsl_00a_evBoxOk 6 ⟨1753, 1785, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_194 :
    m7bbsl_00a_evBoxOk 6 ⟨1785, 1817, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_195 :
    m7bbsl_00a_evBoxOk 6 ⟨1817, 1849, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_196 :
    m7bbsl_00a_evBoxOk 6 ⟨1849, 1881, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_197 :
    m7bbsl_00a_evBoxOk 6 ⟨1881, 1913, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_198 :
    m7bbsl_00a_evBoxOk 6 ⟨1913, 1945, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_199 :
    m7bbsl_00a_evBoxOk 6 ⟨1945, 2009, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_200 :
    m7bbsl_00a_evBoxOk 6 ⟨2009, 2073, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_201 :
    m7bbsl_00a_evBoxOk 6 ⟨2073, 2137, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_202 :
    m7bbsl_00a_evBoxOk 6 ⟨2137, 2201, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_203 :
    m7bbsl_00a_evBoxOk 6 ⟨2201, 2265, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_204 :
    m7bbsl_00a_evBoxOk 6 ⟨2265, 2329, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_205 :
    m7bbsl_00a_evBoxOk 6 ⟨2329, 2393, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_206 :
    m7bbsl_00a_evBoxOk 6 ⟨2393, 2457, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_207 :
    m7bbsl_00a_evBoxOk 6 ⟨2457, 2521, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_208 :
    m7bbsl_00a_evBoxOk 6 ⟨2521, 2585, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_209 :
    m7bbsl_00a_evBoxOk 6 ⟨2585, 2649, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_210 :
    m7bbsl_00a_evBoxOk 6 ⟨2649, 2713, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_211 :
    m7bbsl_00a_evBoxOk 6 ⟨2713, 2777, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_212 :
    m7bbsl_00a_evBoxOk 6 ⟨2777, 2841, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_213 :
    m7bbsl_00a_evBoxOk 6 ⟨2841, 2905, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_214 :
    m7bbsl_00a_evBoxOk 6 ⟨2905, 2969, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_215 :
    m7bbsl_00a_evBoxOk 6 ⟨2969, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      583 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      7 1 (m7bbsl_00a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_59 <|
  hr
private theorem m7bbsl_00a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      733 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      583 64 (m7bbsl_00a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_119 <|
  hr
private theorem m7bbsl_00a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      1337 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      733 64 (m7bbsl_00a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_179 <|
  hr
private theorem m7bbsl_00a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      1337 64 m7bbsl_00a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_ev6_215 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbsl_00a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_m11 m7bbsl_00a_m12 m7bbsl_00a_m22
      m7bbsl_00a_m11Col m7bbsl_00a_m12Col m7bbsl_00a_m22Col
      m7bbsl_00a_hsI m7bbsl_00a_hσI m7bbsl_00a_heI
      6 48 1
      7 1 m7bbsl_00a_ev6_boxes = true :=
  m7bbsl_00a_ev6_ok_s0 <|
  m7bbsl_00a_ev6_ok_s1 <|
  m7bbsl_00a_ev6_ok_s2 <|
  m7bbsl_00a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
