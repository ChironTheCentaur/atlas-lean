/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16abbaCore

/-!
# Mixed Even Chunk 3 for `[0.5165,0.517]x[1.28125,1.281875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8b_16abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16abba_ev6_0 :
    m8b_16abba_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_1 :
    m8b_16abba_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_2 :
    m8b_16abba_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_3 :
    m8b_16abba_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_4 :
    m8b_16abba_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_5 :
    m8b_16abba_evBoxOk 6 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_6 :
    m8b_16abba_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_7 :
    m8b_16abba_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_8 :
    m8b_16abba_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_9 :
    m8b_16abba_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_10 :
    m8b_16abba_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_11 :
    m8b_16abba_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_12 :
    m8b_16abba_evBoxOk 6 ⟨467, 469, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_13 :
    m8b_16abba_evBoxOk 6 ⟨469, 471, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_14 :
    m8b_16abba_evBoxOk 6 ⟨471, 473, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_15 :
    m8b_16abba_evBoxOk 6 ⟨473, 475, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_16 :
    m8b_16abba_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_17 :
    m8b_16abba_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_18 :
    m8b_16abba_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_19 :
    m8b_16abba_evBoxOk 6 ⟨481, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_20 :
    m8b_16abba_evBoxOk 6 ⟨483, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_21 :
    m8b_16abba_evBoxOk 6 ⟨487, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_22 :
    m8b_16abba_evBoxOk 6 ⟨491, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_23 :
    m8b_16abba_evBoxOk 6 ⟨495, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_24 :
    m8b_16abba_evBoxOk 6 ⟨499, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_25 :
    m8b_16abba_evBoxOk 6 ⟨503, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_26 :
    m8b_16abba_evBoxOk 6 ⟨507, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_27 :
    m8b_16abba_evBoxOk 6 ⟨511, 515, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_28 :
    m8b_16abba_evBoxOk 6 ⟨515, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_29 :
    m8b_16abba_evBoxOk 6 ⟨519, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_30 :
    m8b_16abba_evBoxOk 6 ⟨523, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_31 :
    m8b_16abba_evBoxOk 6 ⟨527, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_32 :
    m8b_16abba_evBoxOk 6 ⟨531, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_33 :
    m8b_16abba_evBoxOk 6 ⟨535, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_34 :
    m8b_16abba_evBoxOk 6 ⟨539, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_35 :
    m8b_16abba_evBoxOk 6 ⟨543, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_36 :
    m8b_16abba_evBoxOk 6 ⟨547, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_37 :
    m8b_16abba_evBoxOk 6 ⟨551, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_38 :
    m8b_16abba_evBoxOk 6 ⟨555, 557, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_39 :
    m8b_16abba_evBoxOk 6 ⟨557, 559, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_40 :
    m8b_16abba_evBoxOk 6 ⟨559, 561, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_41 :
    m8b_16abba_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_42 :
    m8b_16abba_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_43 :
    m8b_16abba_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_44 :
    m8b_16abba_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_45 :
    m8b_16abba_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_46 :
    m8b_16abba_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_47 :
    m8b_16abba_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_48 :
    m8b_16abba_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_49 :
    m8b_16abba_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_50 :
    m8b_16abba_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_51 :
    m8b_16abba_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_52 :
    m8b_16abba_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_53 :
    m8b_16abba_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_54 :
    m8b_16abba_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_55 :
    m8b_16abba_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_56 :
    m8b_16abba_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_57 :
    m8b_16abba_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_58 :
    m8b_16abba_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_59 :
    m8b_16abba_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_60 :
    m8b_16abba_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_61 :
    m8b_16abba_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_62 :
    m8b_16abba_evBoxOk 6 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_63 :
    m8b_16abba_evBoxOk 6 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_64 :
    m8b_16abba_evBoxOk 6 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_65 :
    m8b_16abba_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_66 :
    m8b_16abba_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_67 :
    m8b_16abba_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_68 :
    m8b_16abba_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_69 :
    m8b_16abba_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_70 :
    m8b_16abba_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_71 :
    m8b_16abba_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_72 :
    m8b_16abba_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_73 :
    m8b_16abba_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_74 :
    m8b_16abba_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_75 :
    m8b_16abba_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_76 :
    m8b_16abba_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_77 :
    m8b_16abba_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_78 :
    m8b_16abba_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_79 :
    m8b_16abba_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_80 :
    m8b_16abba_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_81 :
    m8b_16abba_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_82 :
    m8b_16abba_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_83 :
    m8b_16abba_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_84 :
    m8b_16abba_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_85 :
    m8b_16abba_evBoxOk 6 ⟨649, 651, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_86 :
    m8b_16abba_evBoxOk 6 ⟨651, 653, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_87 :
    m8b_16abba_evBoxOk 6 ⟨653, 655, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_88 :
    m8b_16abba_evBoxOk 6 ⟨655, 657, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_89 :
    m8b_16abba_evBoxOk 6 ⟨657, 659, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_90 :
    m8b_16abba_evBoxOk 6 ⟨659, 661, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_91 :
    m8b_16abba_evBoxOk 6 ⟨661, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_92 :
    m8b_16abba_evBoxOk 6 ⟨665, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_93 :
    m8b_16abba_evBoxOk 6 ⟨669, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_94 :
    m8b_16abba_evBoxOk 6 ⟨673, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_95 :
    m8b_16abba_evBoxOk 6 ⟨677, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_96 :
    m8b_16abba_evBoxOk 6 ⟨681, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_97 :
    m8b_16abba_evBoxOk 6 ⟨685, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_98 :
    m8b_16abba_evBoxOk 6 ⟨689, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_99 :
    m8b_16abba_evBoxOk 6 ⟨693, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_100 :
    m8b_16abba_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_101 :
    m8b_16abba_evBoxOk 6 ⟨701, 705, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_102 :
    m8b_16abba_evBoxOk 6 ⟨705, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_103 :
    m8b_16abba_evBoxOk 6 ⟨709, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_104 :
    m8b_16abba_evBoxOk 6 ⟨713, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_105 :
    m8b_16abba_evBoxOk 6 ⟨717, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_106 :
    m8b_16abba_evBoxOk 6 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_107 :
    m8b_16abba_evBoxOk 6 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_108 :
    m8b_16abba_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_109 :
    m8b_16abba_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_110 :
    m8b_16abba_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_111 :
    m8b_16abba_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_112 :
    m8b_16abba_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_113 :
    m8b_16abba_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_114 :
    m8b_16abba_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_115 :
    m8b_16abba_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_116 :
    m8b_16abba_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_117 :
    m8b_16abba_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_118 :
    m8b_16abba_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_119 :
    m8b_16abba_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_120 :
    m8b_16abba_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_121 :
    m8b_16abba_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_122 :
    m8b_16abba_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_123 :
    m8b_16abba_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_124 :
    m8b_16abba_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_125 :
    m8b_16abba_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_126 :
    m8b_16abba_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_127 :
    m8b_16abba_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_128 :
    m8b_16abba_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_129 :
    m8b_16abba_evBoxOk 6 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_130 :
    m8b_16abba_evBoxOk 6 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_131 :
    m8b_16abba_evBoxOk 6 ⟨821, 829, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_132 :
    m8b_16abba_evBoxOk 6 ⟨829, 837, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_133 :
    m8b_16abba_evBoxOk 6 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_134 :
    m8b_16abba_evBoxOk 6 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_135 :
    m8b_16abba_evBoxOk 6 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_136 :
    m8b_16abba_evBoxOk 6 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_137 :
    m8b_16abba_evBoxOk 6 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_138 :
    m8b_16abba_evBoxOk 6 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_139 :
    m8b_16abba_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_140 :
    m8b_16abba_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_141 :
    m8b_16abba_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_142 :
    m8b_16abba_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_143 :
    m8b_16abba_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_144 :
    m8b_16abba_evBoxOk 6 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_145 :
    m8b_16abba_evBoxOk 6 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_146 :
    m8b_16abba_evBoxOk 6 ⟨941, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_147 :
    m8b_16abba_evBoxOk 6 ⟨949, 957, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_148 :
    m8b_16abba_evBoxOk 6 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_149 :
    m8b_16abba_evBoxOk 6 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_150 :
    m8b_16abba_evBoxOk 6 ⟨973, 981, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_151 :
    m8b_16abba_evBoxOk 6 ⟨981, 989, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_152 :
    m8b_16abba_evBoxOk 6 ⟨989, 997, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_153 :
    m8b_16abba_evBoxOk 6 ⟨997, 1005, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_154 :
    m8b_16abba_evBoxOk 6 ⟨1005, 1013, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_155 :
    m8b_16abba_evBoxOk 6 ⟨1013, 1021, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_156 :
    m8b_16abba_evBoxOk 6 ⟨1021, 1037, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_157 :
    m8b_16abba_evBoxOk 6 ⟨1037, 1053, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_158 :
    m8b_16abba_evBoxOk 6 ⟨1053, 1069, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_159 :
    m8b_16abba_evBoxOk 6 ⟨1069, 1085, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_160 :
    m8b_16abba_evBoxOk 6 ⟨1085, 1101, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_161 :
    m8b_16abba_evBoxOk 6 ⟨1101, 1117, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_162 :
    m8b_16abba_evBoxOk 6 ⟨1117, 1133, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_163 :
    m8b_16abba_evBoxOk 6 ⟨1133, 1149, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_164 :
    m8b_16abba_evBoxOk 6 ⟨1149, 1165, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_165 :
    m8b_16abba_evBoxOk 6 ⟨1165, 1181, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_166 :
    m8b_16abba_evBoxOk 6 ⟨1181, 1197, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_167 :
    m8b_16abba_evBoxOk 6 ⟨1197, 1213, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_168 :
    m8b_16abba_evBoxOk 6 ⟨1213, 1229, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_169 :
    m8b_16abba_evBoxOk 6 ⟨1229, 1245, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_170 :
    m8b_16abba_evBoxOk 6 ⟨1245, 1261, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_171 :
    m8b_16abba_evBoxOk 6 ⟨1261, 1277, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_172 :
    m8b_16abba_evBoxOk 6 ⟨1277, 1293, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_173 :
    m8b_16abba_evBoxOk 6 ⟨1293, 1309, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_174 :
    m8b_16abba_evBoxOk 6 ⟨1309, 1325, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_175 :
    m8b_16abba_evBoxOk 6 ⟨1325, 1341, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_176 :
    m8b_16abba_evBoxOk 6 ⟨1341, 1373, 64, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_177 :
    m8b_16abba_evBoxOk 6 ⟨1373, 1405, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_178 :
    m8b_16abba_evBoxOk 6 ⟨1405, 1437, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_179 :
    m8b_16abba_evBoxOk 6 ⟨1437, 1469, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_180 :
    m8b_16abba_evBoxOk 6 ⟨1469, 1501, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_181 :
    m8b_16abba_evBoxOk 6 ⟨1501, 1533, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_182 :
    m8b_16abba_evBoxOk 6 ⟨1533, 1565, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_183 :
    m8b_16abba_evBoxOk 6 ⟨1565, 1597, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_184 :
    m8b_16abba_evBoxOk 6 ⟨1597, 1629, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_185 :
    m8b_16abba_evBoxOk 6 ⟨1629, 1661, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_186 :
    m8b_16abba_evBoxOk 6 ⟨1661, 1693, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_187 :
    m8b_16abba_evBoxOk 6 ⟨1693, 1725, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_188 :
    m8b_16abba_evBoxOk 6 ⟨1725, 1757, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_189 :
    m8b_16abba_evBoxOk 6 ⟨1757, 1789, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_190 :
    m8b_16abba_evBoxOk 6 ⟨1789, 1821, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_191 :
    m8b_16abba_evBoxOk 6 ⟨1821, 1853, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_192 :
    m8b_16abba_evBoxOk 6 ⟨1853, 1885, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_193 :
    m8b_16abba_evBoxOk 6 ⟨1885, 1917, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_194 :
    m8b_16abba_evBoxOk 6 ⟨1917, 1949, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_195 :
    m8b_16abba_evBoxOk 6 ⟨1949, 1981, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_196 :
    m8b_16abba_evBoxOk 6 ⟨1981, 2013, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_197 :
    m8b_16abba_evBoxOk 6 ⟨2013, 2077, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_198 :
    m8b_16abba_evBoxOk 6 ⟨2077, 2141, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_199 :
    m8b_16abba_evBoxOk 6 ⟨2141, 2205, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_200 :
    m8b_16abba_evBoxOk 6 ⟨2205, 2269, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_201 :
    m8b_16abba_evBoxOk 6 ⟨2269, 2333, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_202 :
    m8b_16abba_evBoxOk 6 ⟨2333, 2397, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_203 :
    m8b_16abba_evBoxOk 6 ⟨2397, 2461, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_204 :
    m8b_16abba_evBoxOk 6 ⟨2461, 2525, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_205 :
    m8b_16abba_evBoxOk 6 ⟨2525, 2589, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_206 :
    m8b_16abba_evBoxOk 6 ⟨2589, 2653, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_207 :
    m8b_16abba_evBoxOk 6 ⟨2653, 2717, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_208 :
    m8b_16abba_evBoxOk 6 ⟨2717, 2781, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_209 :
    m8b_16abba_evBoxOk 6 ⟨2781, 2845, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_210 :
    m8b_16abba_evBoxOk 6 ⟨2845, 2909, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_211 :
    m8b_16abba_evBoxOk 6 ⟨2909, 2973, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_212 :
    m8b_16abba_evBoxOk 6 ⟨2973, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_16abba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      599 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      7 1 (m8b_16abba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_59 <|
  hr
private theorem m8b_16abba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      777 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      599 64 (m8b_16abba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_119 <|
  hr
private theorem m8b_16abba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      1469 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      777 64 (m8b_16abba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_179 <|
  hr
private theorem m8b_16abba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      1469 64 m8b_16abba_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_16abba_ev6_212 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_16abba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16abba_m11 m8b_16abba_m12 m8b_16abba_m22
      m8b_16abba_m11Col m8b_16abba_m12Col m8b_16abba_m22Col
      m8b_16abba_hsI m8b_16abba_hσI m8b_16abba_heI
      6 48 1
      7 1 m8b_16abba_ev6_boxes = true :=
  m8b_16abba_ev6_ok_s0 <|
  m8b_16abba_ev6_ok_s1 <|
  m8b_16abba_ev6_ok_s2 <|
  m8b_16abba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
