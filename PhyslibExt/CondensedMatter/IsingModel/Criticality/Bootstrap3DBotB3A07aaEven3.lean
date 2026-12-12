/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07aaCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5184]x[1.242,1.2435]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b3a_07aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_07aa_ev6_0 :
    b3a_07aa_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_1 :
    b3a_07aa_evBoxOk 6 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_2 :
    b3a_07aa_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_3 :
    b3a_07aa_evBoxOk 6 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_4 :
    b3a_07aa_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_5 :
    b3a_07aa_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_6 :
    b3a_07aa_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_7 :
    b3a_07aa_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_8 :
    b3a_07aa_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_9 :
    b3a_07aa_evBoxOk 6 ⟨465, 467, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_10 :
    b3a_07aa_evBoxOk 6 ⟨467, 469, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_11 :
    b3a_07aa_evBoxOk 6 ⟨469, 471, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_12 :
    b3a_07aa_evBoxOk 6 ⟨471, 473, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_13 :
    b3a_07aa_evBoxOk 6 ⟨473, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_14 :
    b3a_07aa_evBoxOk 6 ⟨477, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_15 :
    b3a_07aa_evBoxOk 6 ⟨481, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_16 :
    b3a_07aa_evBoxOk 6 ⟨485, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_17 :
    b3a_07aa_evBoxOk 6 ⟨489, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_18 :
    b3a_07aa_evBoxOk 6 ⟨493, 497, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_19 :
    b3a_07aa_evBoxOk 6 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_20 :
    b3a_07aa_evBoxOk 6 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_21 :
    b3a_07aa_evBoxOk 6 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_22 :
    b3a_07aa_evBoxOk 6 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_23 :
    b3a_07aa_evBoxOk 6 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_24 :
    b3a_07aa_evBoxOk 6 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_25 :
    b3a_07aa_evBoxOk 6 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_26 :
    b3a_07aa_evBoxOk 6 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_27 :
    b3a_07aa_evBoxOk 6 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_28 :
    b3a_07aa_evBoxOk 6 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_29 :
    b3a_07aa_evBoxOk 6 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_30 :
    b3a_07aa_evBoxOk 6 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_31 :
    b3a_07aa_evBoxOk 6 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_32 :
    b3a_07aa_evBoxOk 6 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_33 :
    b3a_07aa_evBoxOk 6 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_34 :
    b3a_07aa_evBoxOk 6 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_35 :
    b3a_07aa_evBoxOk 6 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_36 :
    b3a_07aa_evBoxOk 6 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_37 :
    b3a_07aa_evBoxOk 6 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_38 :
    b3a_07aa_evBoxOk 6 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_39 :
    b3a_07aa_evBoxOk 6 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_40 :
    b3a_07aa_evBoxOk 6 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_41 :
    b3a_07aa_evBoxOk 6 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_42 :
    b3a_07aa_evBoxOk 6 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_43 :
    b3a_07aa_evBoxOk 6 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_44 :
    b3a_07aa_evBoxOk 6 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_45 :
    b3a_07aa_evBoxOk 6 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_46 :
    b3a_07aa_evBoxOk 6 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_47 :
    b3a_07aa_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_48 :
    b3a_07aa_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_49 :
    b3a_07aa_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_50 :
    b3a_07aa_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_51 :
    b3a_07aa_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_52 :
    b3a_07aa_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_53 :
    b3a_07aa_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_54 :
    b3a_07aa_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_55 :
    b3a_07aa_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_56 :
    b3a_07aa_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_57 :
    b3a_07aa_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_58 :
    b3a_07aa_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_59 :
    b3a_07aa_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_60 :
    b3a_07aa_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_61 :
    b3a_07aa_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_62 :
    b3a_07aa_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_63 :
    b3a_07aa_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_64 :
    b3a_07aa_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_65 :
    b3a_07aa_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_66 :
    b3a_07aa_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_67 :
    b3a_07aa_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_68 :
    b3a_07aa_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_69 :
    b3a_07aa_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_70 :
    b3a_07aa_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_71 :
    b3a_07aa_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_72 :
    b3a_07aa_evBoxOk 6 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_73 :
    b3a_07aa_evBoxOk 6 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_74 :
    b3a_07aa_evBoxOk 6 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_75 :
    b3a_07aa_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_76 :
    b3a_07aa_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_77 :
    b3a_07aa_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_78 :
    b3a_07aa_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_79 :
    b3a_07aa_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_80 :
    b3a_07aa_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_81 :
    b3a_07aa_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_82 :
    b3a_07aa_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_83 :
    b3a_07aa_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_84 :
    b3a_07aa_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_85 :
    b3a_07aa_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_86 :
    b3a_07aa_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_87 :
    b3a_07aa_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_88 :
    b3a_07aa_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_89 :
    b3a_07aa_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_90 :
    b3a_07aa_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_91 :
    b3a_07aa_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_92 :
    b3a_07aa_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_93 :
    b3a_07aa_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_94 :
    b3a_07aa_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_95 :
    b3a_07aa_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_96 :
    b3a_07aa_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_97 :
    b3a_07aa_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_98 :
    b3a_07aa_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_99 :
    b3a_07aa_evBoxOk 6 ⟨657, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_100 :
    b3a_07aa_evBoxOk 6 ⟨661, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_101 :
    b3a_07aa_evBoxOk 6 ⟨665, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_102 :
    b3a_07aa_evBoxOk 6 ⟨669, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_103 :
    b3a_07aa_evBoxOk 6 ⟨673, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_104 :
    b3a_07aa_evBoxOk 6 ⟨677, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_105 :
    b3a_07aa_evBoxOk 6 ⟨681, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_106 :
    b3a_07aa_evBoxOk 6 ⟨685, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_107 :
    b3a_07aa_evBoxOk 6 ⟨689, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_108 :
    b3a_07aa_evBoxOk 6 ⟨693, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_109 :
    b3a_07aa_evBoxOk 6 ⟨697, 701, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_110 :
    b3a_07aa_evBoxOk 6 ⟨701, 705, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_111 :
    b3a_07aa_evBoxOk 6 ⟨705, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_112 :
    b3a_07aa_evBoxOk 6 ⟨709, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_113 :
    b3a_07aa_evBoxOk 6 ⟨713, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_114 :
    b3a_07aa_evBoxOk 6 ⟨717, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_115 :
    b3a_07aa_evBoxOk 6 ⟨721, 729, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_116 :
    b3a_07aa_evBoxOk 6 ⟨729, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_117 :
    b3a_07aa_evBoxOk 6 ⟨737, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_118 :
    b3a_07aa_evBoxOk 6 ⟨745, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_119 :
    b3a_07aa_evBoxOk 6 ⟨753, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_120 :
    b3a_07aa_evBoxOk 6 ⟨761, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_121 :
    b3a_07aa_evBoxOk 6 ⟨769, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_122 :
    b3a_07aa_evBoxOk 6 ⟨777, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_123 :
    b3a_07aa_evBoxOk 6 ⟨785, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_124 :
    b3a_07aa_evBoxOk 6 ⟨793, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_125 :
    b3a_07aa_evBoxOk 6 ⟨801, 809, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_126 :
    b3a_07aa_evBoxOk 6 ⟨809, 817, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_127 :
    b3a_07aa_evBoxOk 6 ⟨817, 825, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_128 :
    b3a_07aa_evBoxOk 6 ⟨825, 841, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_129 :
    b3a_07aa_evBoxOk 6 ⟨841, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_130 :
    b3a_07aa_evBoxOk 6 ⟨857, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_131 :
    b3a_07aa_evBoxOk 6 ⟨873, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_132 :
    b3a_07aa_evBoxOk 6 ⟨889, 905, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_133 :
    b3a_07aa_evBoxOk 6 ⟨905, 921, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_134 :
    b3a_07aa_evBoxOk 6 ⟨921, 937, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_135 :
    b3a_07aa_evBoxOk 6 ⟨937, 953, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_136 :
    b3a_07aa_evBoxOk 6 ⟨953, 969, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_137 :
    b3a_07aa_evBoxOk 6 ⟨969, 985, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_138 :
    b3a_07aa_evBoxOk 6 ⟨985, 1001, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_139 :
    b3a_07aa_evBoxOk 6 ⟨1001, 1017, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_140 :
    b3a_07aa_evBoxOk 6 ⟨1017, 1033, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_141 :
    b3a_07aa_evBoxOk 6 ⟨1033, 1065, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_142 :
    b3a_07aa_evBoxOk 6 ⟨1065, 1097, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_143 :
    b3a_07aa_evBoxOk 6 ⟨1097, 1129, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_144 :
    b3a_07aa_evBoxOk 6 ⟨1129, 1161, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_145 :
    b3a_07aa_evBoxOk 6 ⟨1161, 1193, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_146 :
    b3a_07aa_evBoxOk 6 ⟨1193, 1225, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_147 :
    b3a_07aa_evBoxOk 6 ⟨1225, 1257, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_148 :
    b3a_07aa_evBoxOk 6 ⟨1257, 1289, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_149 :
    b3a_07aa_evBoxOk 6 ⟨1289, 1321, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_150 :
    b3a_07aa_evBoxOk 6 ⟨1321, 1353, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_151 :
    b3a_07aa_evBoxOk 6 ⟨1353, 1385, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_152 :
    b3a_07aa_evBoxOk 6 ⟨1385, 1417, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_153 :
    b3a_07aa_evBoxOk 6 ⟨1417, 1449, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_154 :
    b3a_07aa_evBoxOk 6 ⟨1449, 1481, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_155 :
    b3a_07aa_evBoxOk 6 ⟨1481, 1545, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_156 :
    b3a_07aa_evBoxOk 6 ⟨1545, 1609, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_157 :
    b3a_07aa_evBoxOk 6 ⟨1609, 1673, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_158 :
    b3a_07aa_evBoxOk 6 ⟨1673, 1737, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_159 :
    b3a_07aa_evBoxOk 6 ⟨1737, 1801, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_160 :
    b3a_07aa_evBoxOk 6 ⟨1801, 1865, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_161 :
    b3a_07aa_evBoxOk 6 ⟨1865, 1929, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_162 :
    b3a_07aa_evBoxOk 6 ⟨1929, 1993, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_163 :
    b3a_07aa_evBoxOk 6 ⟨1993, 2057, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_164 :
    b3a_07aa_evBoxOk 6 ⟨2057, 2121, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_165 :
    b3a_07aa_evBoxOk 6 ⟨2121, 2185, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_166 :
    b3a_07aa_evBoxOk 6 ⟨2185, 2249, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_167 :
    b3a_07aa_evBoxOk 6 ⟨2249, 2313, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_168 :
    b3a_07aa_evBoxOk 6 ⟨2313, 2377, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_169 :
    b3a_07aa_evBoxOk 6 ⟨2377, 2441, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_170 :
    b3a_07aa_evBoxOk 6 ⟨2441, 2505, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_171 :
    b3a_07aa_evBoxOk 6 ⟨2505, 2633, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_172 :
    b3a_07aa_evBoxOk 6 ⟨2633, 2761, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_173 :
    b3a_07aa_evBoxOk 6 ⟨2761, 2889, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_174 :
    b3a_07aa_evBoxOk 6 ⟨5778, 5961, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_175 :
    b3a_07aa_evBoxOk 6 ⟨5961, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_07aa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      579 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      7 1 (b3a_07aa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_59 <|
  hr
private theorem b3a_07aa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      761 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      579 64 (b3a_07aa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_119 <|
  hr
private theorem b3a_07aa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      761 64 b3a_07aa_ev6_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_07aa_ev6_175 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3a_07aa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_07aa_m11 b3a_07aa_m12 b3a_07aa_m22
      b3a_07aa_m11Col b3a_07aa_m12Col b3a_07aa_m22Col
      b3a_07aa_hsI b3a_07aa_hσI b3a_07aa_heI
      6 48 1
      7 1 b3a_07aa_ev6_boxes = true :=
  b3a_07aa_ev6_ok_s0 <|
  b3a_07aa_ev6_ok_s1 <|
  b3a_07aa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
