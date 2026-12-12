/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00aCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5184]x[1.2,1.203]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b3a_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_00a_ev6_0 :
    b3a_00a_evBoxOk 6 ⟨448, 449, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_1 :
    b3a_00a_evBoxOk 6 ⟨449, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_2 :
    b3a_00a_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_3 :
    b3a_00a_evBoxOk 6 ⟨453, 455, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_4 :
    b3a_00a_evBoxOk 6 ⟨455, 457, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_5 :
    b3a_00a_evBoxOk 6 ⟨457, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_6 :
    b3a_00a_evBoxOk 6 ⟨461, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_7 :
    b3a_00a_evBoxOk 6 ⟨465, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_8 :
    b3a_00a_evBoxOk 6 ⟨469, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_9 :
    b3a_00a_evBoxOk 6 ⟨473, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_10 :
    b3a_00a_evBoxOk 6 ⟨477, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_11 :
    b3a_00a_evBoxOk 6 ⟨481, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_12 :
    b3a_00a_evBoxOk 6 ⟨485, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_13 :
    b3a_00a_evBoxOk 6 ⟨489, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_14 :
    b3a_00a_evBoxOk 6 ⟨493, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_15 :
    b3a_00a_evBoxOk 6 ⟨497, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_16 :
    b3a_00a_evBoxOk 6 ⟨501, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_17 :
    b3a_00a_evBoxOk 6 ⟨505, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_18 :
    b3a_00a_evBoxOk 6 ⟨509, 513, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_19 :
    b3a_00a_evBoxOk 6 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_20 :
    b3a_00a_evBoxOk 6 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_21 :
    b3a_00a_evBoxOk 6 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_22 :
    b3a_00a_evBoxOk 6 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_23 :
    b3a_00a_evBoxOk 6 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_24 :
    b3a_00a_evBoxOk 6 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_25 :
    b3a_00a_evBoxOk 6 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_26 :
    b3a_00a_evBoxOk 6 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_27 :
    b3a_00a_evBoxOk 6 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_28 :
    b3a_00a_evBoxOk 6 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_29 :
    b3a_00a_evBoxOk 6 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_30 :
    b3a_00a_evBoxOk 6 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_31 :
    b3a_00a_evBoxOk 6 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_32 :
    b3a_00a_evBoxOk 6 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_33 :
    b3a_00a_evBoxOk 6 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_34 :
    b3a_00a_evBoxOk 6 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_35 :
    b3a_00a_evBoxOk 6 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_36 :
    b3a_00a_evBoxOk 6 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_37 :
    b3a_00a_evBoxOk 6 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_38 :
    b3a_00a_evBoxOk 6 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_39 :
    b3a_00a_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_40 :
    b3a_00a_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_41 :
    b3a_00a_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_42 :
    b3a_00a_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_43 :
    b3a_00a_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_44 :
    b3a_00a_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_45 :
    b3a_00a_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_46 :
    b3a_00a_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_47 :
    b3a_00a_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_48 :
    b3a_00a_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_49 :
    b3a_00a_evBoxOk 6 ⟨573, 577, 64, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_50 :
    b3a_00a_evBoxOk 6 ⟨577, 581, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_51 :
    b3a_00a_evBoxOk 6 ⟨581, 585, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_52 :
    b3a_00a_evBoxOk 6 ⟨585, 589, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_53 :
    b3a_00a_evBoxOk 6 ⟨589, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_54 :
    b3a_00a_evBoxOk 6 ⟨593, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_55 :
    b3a_00a_evBoxOk 6 ⟨597, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_56 :
    b3a_00a_evBoxOk 6 ⟨601, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_57 :
    b3a_00a_evBoxOk 6 ⟨605, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_58 :
    b3a_00a_evBoxOk 6 ⟨609, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_59 :
    b3a_00a_evBoxOk 6 ⟨613, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_60 :
    b3a_00a_evBoxOk 6 ⟨617, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_61 :
    b3a_00a_evBoxOk 6 ⟨621, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_62 :
    b3a_00a_evBoxOk 6 ⟨625, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_63 :
    b3a_00a_evBoxOk 6 ⟨629, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_64 :
    b3a_00a_evBoxOk 6 ⟨633, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_65 :
    b3a_00a_evBoxOk 6 ⟨637, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_66 :
    b3a_00a_evBoxOk 6 ⟨641, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_67 :
    b3a_00a_evBoxOk 6 ⟨645, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_68 :
    b3a_00a_evBoxOk 6 ⟨649, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_69 :
    b3a_00a_evBoxOk 6 ⟨653, 657, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_70 :
    b3a_00a_evBoxOk 6 ⟨657, 661, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_71 :
    b3a_00a_evBoxOk 6 ⟨661, 665, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_72 :
    b3a_00a_evBoxOk 6 ⟨665, 669, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_73 :
    b3a_00a_evBoxOk 6 ⟨669, 673, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_74 :
    b3a_00a_evBoxOk 6 ⟨673, 677, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_75 :
    b3a_00a_evBoxOk 6 ⟨677, 681, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_76 :
    b3a_00a_evBoxOk 6 ⟨681, 685, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_77 :
    b3a_00a_evBoxOk 6 ⟨685, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_78 :
    b3a_00a_evBoxOk 6 ⟨689, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_79 :
    b3a_00a_evBoxOk 6 ⟨693, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_80 :
    b3a_00a_evBoxOk 6 ⟨697, 701, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_81 :
    b3a_00a_evBoxOk 6 ⟨701, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_82 :
    b3a_00a_evBoxOk 6 ⟨709, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_83 :
    b3a_00a_evBoxOk 6 ⟨717, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_84 :
    b3a_00a_evBoxOk 6 ⟨725, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_85 :
    b3a_00a_evBoxOk 6 ⟨733, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_86 :
    b3a_00a_evBoxOk 6 ⟨741, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_87 :
    b3a_00a_evBoxOk 6 ⟨749, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_88 :
    b3a_00a_evBoxOk 6 ⟨757, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_89 :
    b3a_00a_evBoxOk 6 ⟨765, 773, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_90 :
    b3a_00a_evBoxOk 6 ⟨773, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_91 :
    b3a_00a_evBoxOk 6 ⟨781, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_92 :
    b3a_00a_evBoxOk 6 ⟨789, 797, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_93 :
    b3a_00a_evBoxOk 6 ⟨797, 805, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_94 :
    b3a_00a_evBoxOk 6 ⟨805, 813, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_95 :
    b3a_00a_evBoxOk 6 ⟨813, 829, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_96 :
    b3a_00a_evBoxOk 6 ⟨829, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_97 :
    b3a_00a_evBoxOk 6 ⟨845, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_98 :
    b3a_00a_evBoxOk 6 ⟨861, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_99 :
    b3a_00a_evBoxOk 6 ⟨877, 893, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_100 :
    b3a_00a_evBoxOk 6 ⟨893, 909, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_101 :
    b3a_00a_evBoxOk 6 ⟨909, 925, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_102 :
    b3a_00a_evBoxOk 6 ⟨925, 941, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_103 :
    b3a_00a_evBoxOk 6 ⟨941, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_104 :
    b3a_00a_evBoxOk 6 ⟨957, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_105 :
    b3a_00a_evBoxOk 6 ⟨973, 989, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_106 :
    b3a_00a_evBoxOk 6 ⟨989, 1005, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_107 :
    b3a_00a_evBoxOk 6 ⟨1005, 1021, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_108 :
    b3a_00a_evBoxOk 6 ⟨1021, 1053, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_109 :
    b3a_00a_evBoxOk 6 ⟨1053, 1085, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_110 :
    b3a_00a_evBoxOk 6 ⟨1085, 1117, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_111 :
    b3a_00a_evBoxOk 6 ⟨1117, 1149, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_112 :
    b3a_00a_evBoxOk 6 ⟨1149, 1181, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_113 :
    b3a_00a_evBoxOk 6 ⟨1181, 1213, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_114 :
    b3a_00a_evBoxOk 6 ⟨1213, 1245, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_115 :
    b3a_00a_evBoxOk 6 ⟨1245, 1277, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_116 :
    b3a_00a_evBoxOk 6 ⟨1277, 1309, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_117 :
    b3a_00a_evBoxOk 6 ⟨1309, 1341, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_118 :
    b3a_00a_evBoxOk 6 ⟨1341, 1373, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_119 :
    b3a_00a_evBoxOk 6 ⟨1373, 1405, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_120 :
    b3a_00a_evBoxOk 6 ⟨1405, 1437, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_121 :
    b3a_00a_evBoxOk 6 ⟨1437, 1469, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_122 :
    b3a_00a_evBoxOk 6 ⟨1469, 1533, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_123 :
    b3a_00a_evBoxOk 6 ⟨1533, 1597, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_124 :
    b3a_00a_evBoxOk 6 ⟨1597, 1661, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_125 :
    b3a_00a_evBoxOk 6 ⟨1661, 1725, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_126 :
    b3a_00a_evBoxOk 6 ⟨1725, 1789, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_127 :
    b3a_00a_evBoxOk 6 ⟨1789, 1853, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_128 :
    b3a_00a_evBoxOk 6 ⟨1853, 1917, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_129 :
    b3a_00a_evBoxOk 6 ⟨1917, 1981, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_130 :
    b3a_00a_evBoxOk 6 ⟨1981, 2045, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_131 :
    b3a_00a_evBoxOk 6 ⟨2045, 2109, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_132 :
    b3a_00a_evBoxOk 6 ⟨2109, 2173, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_133 :
    b3a_00a_evBoxOk 6 ⟨2173, 2237, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_134 :
    b3a_00a_evBoxOk 6 ⟨2237, 2301, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_135 :
    b3a_00a_evBoxOk 6 ⟨2301, 2365, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_136 :
    b3a_00a_evBoxOk 6 ⟨2365, 2429, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_137 :
    b3a_00a_evBoxOk 6 ⟨2429, 2493, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_138 :
    b3a_00a_evBoxOk 6 ⟨2493, 2621, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_139 :
    b3a_00a_evBoxOk 6 ⟨2621, 2749, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_140 :
    b3a_00a_evBoxOk 6 ⟨2749, 2877, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_141 :
    b3a_00a_evBoxOk 6 ⟨5754, 5949, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_142 :
    b3a_00a_evBoxOk 6 ⟨5949, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3a_00a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      617 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      7 1 (b3a_00a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_59 <|
  hr
private theorem b3a_00a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      1405 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      617 64 (b3a_00a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_119 <|
  hr
private theorem b3a_00a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      1405 64 b3a_00a_ev6_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3a_00a_ev6_142 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3a_00a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_00a_m11 b3a_00a_m12 b3a_00a_m22
      b3a_00a_m11Col b3a_00a_m12Col b3a_00a_m22Col
      b3a_00a_hsI b3a_00a_hσI b3a_00a_heI
      6 48 1
      7 1 b3a_00a_ev6_boxes = true :=
  b3a_00a_ev6_ok_s0 <|
  b3a_00a_ev6_ok_s1 <|
  b3a_00a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
