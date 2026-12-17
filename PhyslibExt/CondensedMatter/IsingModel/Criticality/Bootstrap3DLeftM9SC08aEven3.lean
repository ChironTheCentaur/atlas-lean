/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08aCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.5165]x[1.378,1.3785]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9sc_08a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08a_ev6_0 :
    m9sc_08a_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_1 :
    m9sc_08a_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_2 :
    m9sc_08a_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_3 :
    m9sc_08a_evBoxOk 6 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_4 :
    m9sc_08a_evBoxOk 6 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_5 :
    m9sc_08a_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_6 :
    m9sc_08a_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_7 :
    m9sc_08a_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_8 :
    m9sc_08a_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_9 :
    m9sc_08a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_10 :
    m9sc_08a_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_11 :
    m9sc_08a_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_12 :
    m9sc_08a_evBoxOk 6 ⟨459, 461, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_13 :
    m9sc_08a_evBoxOk 6 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_14 :
    m9sc_08a_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_15 :
    m9sc_08a_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_16 :
    m9sc_08a_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_17 :
    m9sc_08a_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_18 :
    m9sc_08a_evBoxOk 6 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_19 :
    m9sc_08a_evBoxOk 6 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_20 :
    m9sc_08a_evBoxOk 6 ⟨475, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_21 :
    m9sc_08a_evBoxOk 6 ⟨477, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_22 :
    m9sc_08a_evBoxOk 6 ⟨479, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_23 :
    m9sc_08a_evBoxOk 6 ⟨481, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_24 :
    m9sc_08a_evBoxOk 6 ⟨483, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_25 :
    m9sc_08a_evBoxOk 6 ⟨485, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_26 :
    m9sc_08a_evBoxOk 6 ⟨487, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_27 :
    m9sc_08a_evBoxOk 6 ⟨489, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_28 :
    m9sc_08a_evBoxOk 6 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_29 :
    m9sc_08a_evBoxOk 6 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_30 :
    m9sc_08a_evBoxOk 6 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_31 :
    m9sc_08a_evBoxOk 6 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_32 :
    m9sc_08a_evBoxOk 6 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_33 :
    m9sc_08a_evBoxOk 6 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_34 :
    m9sc_08a_evBoxOk 6 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_35 :
    m9sc_08a_evBoxOk 6 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_36 :
    m9sc_08a_evBoxOk 6 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_37 :
    m9sc_08a_evBoxOk 6 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_38 :
    m9sc_08a_evBoxOk 6 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_39 :
    m9sc_08a_evBoxOk 6 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_40 :
    m9sc_08a_evBoxOk 6 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_41 :
    m9sc_08a_evBoxOk 6 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_42 :
    m9sc_08a_evBoxOk 6 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_43 :
    m9sc_08a_evBoxOk 6 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_44 :
    m9sc_08a_evBoxOk 6 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_45 :
    m9sc_08a_evBoxOk 6 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_46 :
    m9sc_08a_evBoxOk 6 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_47 :
    m9sc_08a_evBoxOk 6 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_48 :
    m9sc_08a_evBoxOk 6 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_49 :
    m9sc_08a_evBoxOk 6 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_50 :
    m9sc_08a_evBoxOk 6 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_51 :
    m9sc_08a_evBoxOk 6 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_52 :
    m9sc_08a_evBoxOk 6 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_53 :
    m9sc_08a_evBoxOk 6 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_54 :
    m9sc_08a_evBoxOk 6 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_55 :
    m9sc_08a_evBoxOk 6 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_56 :
    m9sc_08a_evBoxOk 6 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_57 :
    m9sc_08a_evBoxOk 6 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_58 :
    m9sc_08a_evBoxOk 6 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_59 :
    m9sc_08a_evBoxOk 6 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_60 :
    m9sc_08a_evBoxOk 6 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_61 :
    m9sc_08a_evBoxOk 6 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_62 :
    m9sc_08a_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_63 :
    m9sc_08a_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_64 :
    m9sc_08a_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_65 :
    m9sc_08a_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_66 :
    m9sc_08a_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_67 :
    m9sc_08a_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_68 :
    m9sc_08a_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_69 :
    m9sc_08a_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_70 :
    m9sc_08a_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_71 :
    m9sc_08a_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_72 :
    m9sc_08a_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_73 :
    m9sc_08a_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_74 :
    m9sc_08a_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_75 :
    m9sc_08a_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_76 :
    m9sc_08a_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_77 :
    m9sc_08a_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_78 :
    m9sc_08a_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_79 :
    m9sc_08a_evBoxOk 6 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_80 :
    m9sc_08a_evBoxOk 6 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_81 :
    m9sc_08a_evBoxOk 6 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_82 :
    m9sc_08a_evBoxOk 6 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_83 :
    m9sc_08a_evBoxOk 6 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_84 :
    m9sc_08a_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_85 :
    m9sc_08a_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_86 :
    m9sc_08a_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_87 :
    m9sc_08a_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_88 :
    m9sc_08a_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_89 :
    m9sc_08a_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_90 :
    m9sc_08a_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_91 :
    m9sc_08a_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_92 :
    m9sc_08a_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_93 :
    m9sc_08a_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_94 :
    m9sc_08a_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_95 :
    m9sc_08a_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_96 :
    m9sc_08a_evBoxOk 6 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_97 :
    m9sc_08a_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_98 :
    m9sc_08a_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_99 :
    m9sc_08a_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_100 :
    m9sc_08a_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_101 :
    m9sc_08a_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_102 :
    m9sc_08a_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_103 :
    m9sc_08a_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_104 :
    m9sc_08a_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_105 :
    m9sc_08a_evBoxOk 6 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_106 :
    m9sc_08a_evBoxOk 6 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_107 :
    m9sc_08a_evBoxOk 6 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_108 :
    m9sc_08a_evBoxOk 6 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_109 :
    m9sc_08a_evBoxOk 6 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_110 :
    m9sc_08a_evBoxOk 6 ⟨628, 629, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_111 :
    m9sc_08a_evBoxOk 6 ⟨629, 630, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_112 :
    m9sc_08a_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_113 :
    m9sc_08a_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_114 :
    m9sc_08a_evBoxOk 6 ⟨1262, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_115 :
    m9sc_08a_evBoxOk 6 ⟨1263, 1264, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_116 :
    m9sc_08a_evBoxOk 6 ⟨1264, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_117 :
    m9sc_08a_evBoxOk 6 ⟨1265, 1266, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_118 :
    m9sc_08a_evBoxOk 6 ⟨1266, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_119 :
    m9sc_08a_evBoxOk 6 ⟨1267, 1268, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_120 :
    m9sc_08a_evBoxOk 6 ⟨1268, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_121 :
    m9sc_08a_evBoxOk 6 ⟨1269, 1270, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_122 :
    m9sc_08a_evBoxOk 6 ⟨1270, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_123 :
    m9sc_08a_evBoxOk 6 ⟨1271, 1272, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_124 :
    m9sc_08a_evBoxOk 6 ⟨1272, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_125 :
    m9sc_08a_evBoxOk 6 ⟨1273, 1274, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_126 :
    m9sc_08a_evBoxOk 6 ⟨1274, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_127 :
    m9sc_08a_evBoxOk 6 ⟨1275, 1276, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_128 :
    m9sc_08a_evBoxOk 6 ⟨1276, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_129 :
    m9sc_08a_evBoxOk 6 ⟨1277, 1278, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_130 :
    m9sc_08a_evBoxOk 6 ⟨1278, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_131 :
    m9sc_08a_evBoxOk 6 ⟨1279, 1281, 128, 20, 9, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_132 :
    m9sc_08a_evBoxOk 6 ⟨1281, 1283, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_133 :
    m9sc_08a_evBoxOk 6 ⟨1283, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_134 :
    m9sc_08a_evBoxOk 6 ⟨1285, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_135 :
    m9sc_08a_evBoxOk 6 ⟨1287, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_136 :
    m9sc_08a_evBoxOk 6 ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_137 :
    m9sc_08a_evBoxOk 6 ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_138 :
    m9sc_08a_evBoxOk 6 ⟨1293, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_139 :
    m9sc_08a_evBoxOk 6 ⟨1295, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_140 :
    m9sc_08a_evBoxOk 6 ⟨1297, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_141 :
    m9sc_08a_evBoxOk 6 ⟨1299, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_142 :
    m9sc_08a_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_143 :
    m9sc_08a_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_144 :
    m9sc_08a_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_145 :
    m9sc_08a_evBoxOk 6 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_146 :
    m9sc_08a_evBoxOk 6 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_147 :
    m9sc_08a_evBoxOk 6 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_148 :
    m9sc_08a_evBoxOk 6 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_149 :
    m9sc_08a_evBoxOk 6 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_150 :
    m9sc_08a_evBoxOk 6 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_151 :
    m9sc_08a_evBoxOk 6 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_152 :
    m9sc_08a_evBoxOk 6 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_153 :
    m9sc_08a_evBoxOk 6 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_154 :
    m9sc_08a_evBoxOk 6 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_155 :
    m9sc_08a_evBoxOk 6 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_156 :
    m9sc_08a_evBoxOk 6 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_157 :
    m9sc_08a_evBoxOk 6 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_158 :
    m9sc_08a_evBoxOk 6 ⟨1333, 1337, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_159 :
    m9sc_08a_evBoxOk 6 ⟨1337, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_160 :
    m9sc_08a_evBoxOk 6 ⟨1341, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_161 :
    m9sc_08a_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_162 :
    m9sc_08a_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_163 :
    m9sc_08a_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_164 :
    m9sc_08a_evBoxOk 6 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_165 :
    m9sc_08a_evBoxOk 6 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_166 :
    m9sc_08a_evBoxOk 6 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_167 :
    m9sc_08a_evBoxOk 6 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_168 :
    m9sc_08a_evBoxOk 6 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_169 :
    m9sc_08a_evBoxOk 6 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_170 :
    m9sc_08a_evBoxOk 6 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_171 :
    m9sc_08a_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_172 :
    m9sc_08a_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_173 :
    m9sc_08a_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_174 :
    m9sc_08a_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_175 :
    m9sc_08a_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_176 :
    m9sc_08a_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_177 :
    m9sc_08a_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_178 :
    m9sc_08a_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_179 :
    m9sc_08a_evBoxOk 6 ⟨1417, 1421, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_180 :
    m9sc_08a_evBoxOk 6 ⟨1421, 1425, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_181 :
    m9sc_08a_evBoxOk 6 ⟨1425, 1429, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_182 :
    m9sc_08a_evBoxOk 6 ⟨1429, 1433, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_183 :
    m9sc_08a_evBoxOk 6 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_184 :
    m9sc_08a_evBoxOk 6 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_185 :
    m9sc_08a_evBoxOk 6 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_186 :
    m9sc_08a_evBoxOk 6 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_187 :
    m9sc_08a_evBoxOk 6 ⟨1449, 1457, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_188 :
    m9sc_08a_evBoxOk 6 ⟨1457, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_189 :
    m9sc_08a_evBoxOk 6 ⟨1465, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_190 :
    m9sc_08a_evBoxOk 6 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_191 :
    m9sc_08a_evBoxOk 6 ⟨1481, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_192 :
    m9sc_08a_evBoxOk 6 ⟨1489, 1497, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_193 :
    m9sc_08a_evBoxOk 6 ⟨1497, 1505, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_194 :
    m9sc_08a_evBoxOk 6 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_195 :
    m9sc_08a_evBoxOk 6 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_196 :
    m9sc_08a_evBoxOk 6 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_197 :
    m9sc_08a_evBoxOk 6 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_198 :
    m9sc_08a_evBoxOk 6 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_199 :
    m9sc_08a_evBoxOk 6 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_200 :
    m9sc_08a_evBoxOk 6 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_201 :
    m9sc_08a_evBoxOk 6 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_202 :
    m9sc_08a_evBoxOk 6 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_203 :
    m9sc_08a_evBoxOk 6 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_204 :
    m9sc_08a_evBoxOk 6 ⟨1585, 1593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_205 :
    m9sc_08a_evBoxOk 6 ⟨1593, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_206 :
    m9sc_08a_evBoxOk 6 ⟨1601, 1609, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_207 :
    m9sc_08a_evBoxOk 6 ⟨1609, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_208 :
    m9sc_08a_evBoxOk 6 ⟨1617, 1625, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_209 :
    m9sc_08a_evBoxOk 6 ⟨1625, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_210 :
    m9sc_08a_evBoxOk 6 ⟨1633, 1641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_211 :
    m9sc_08a_evBoxOk 6 ⟨1641, 1649, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_212 :
    m9sc_08a_evBoxOk 6 ⟨1649, 1657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_213 :
    m9sc_08a_evBoxOk 6 ⟨1657, 1665, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_214 :
    m9sc_08a_evBoxOk 6 ⟨1665, 1673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_215 :
    m9sc_08a_evBoxOk 6 ⟨1673, 1689, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_216 :
    m9sc_08a_evBoxOk 6 ⟨1689, 1705, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_217 :
    m9sc_08a_evBoxOk 6 ⟨1705, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_218 :
    m9sc_08a_evBoxOk 6 ⟨1721, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_219 :
    m9sc_08a_evBoxOk 6 ⟨1737, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_220 :
    m9sc_08a_evBoxOk 6 ⟨1753, 1769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_221 :
    m9sc_08a_evBoxOk 6 ⟨1769, 1785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_222 :
    m9sc_08a_evBoxOk 6 ⟨1785, 1801, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_223 :
    m9sc_08a_evBoxOk 6 ⟨1801, 1817, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_224 :
    m9sc_08a_evBoxOk 6 ⟨1817, 1833, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_225 :
    m9sc_08a_evBoxOk 6 ⟨1833, 1849, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_226 :
    m9sc_08a_evBoxOk 6 ⟨1849, 1865, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_227 :
    m9sc_08a_evBoxOk 6 ⟨1865, 1881, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_228 :
    m9sc_08a_evBoxOk 6 ⟨1881, 1897, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_229 :
    m9sc_08a_evBoxOk 6 ⟨1897, 1913, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_230 :
    m9sc_08a_evBoxOk 6 ⟨1913, 1929, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_231 :
    m9sc_08a_evBoxOk 6 ⟨1929, 1945, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_232 :
    m9sc_08a_evBoxOk 6 ⟨1945, 1961, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_233 :
    m9sc_08a_evBoxOk 6 ⟨1961, 1977, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_234 :
    m9sc_08a_evBoxOk 6 ⟨1977, 1993, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_235 :
    m9sc_08a_evBoxOk 6 ⟨1993, 2009, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_236 :
    m9sc_08a_evBoxOk 6 ⟨2009, 2025, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_237 :
    m9sc_08a_evBoxOk 6 ⟨2025, 2041, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_238 :
    m9sc_08a_evBoxOk 6 ⟨2041, 2057, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_239 :
    m9sc_08a_evBoxOk 6 ⟨2057, 2089, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_240 :
    m9sc_08a_evBoxOk 6 ⟨2089, 2121, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_241 :
    m9sc_08a_evBoxOk 6 ⟨2121, 2153, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_242 :
    m9sc_08a_evBoxOk 6 ⟨2153, 2185, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_243 :
    m9sc_08a_evBoxOk 6 ⟨2185, 2217, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_244 :
    m9sc_08a_evBoxOk 6 ⟨2217, 2249, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_245 :
    m9sc_08a_evBoxOk 6 ⟨2249, 2281, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_246 :
    m9sc_08a_evBoxOk 6 ⟨2281, 2313, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_247 :
    m9sc_08a_evBoxOk 6 ⟨2313, 2345, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_248 :
    m9sc_08a_evBoxOk 6 ⟨2345, 2377, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_249 :
    m9sc_08a_evBoxOk 6 ⟨2377, 2409, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_250 :
    m9sc_08a_evBoxOk 6 ⟨2409, 2441, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_251 :
    m9sc_08a_evBoxOk 6 ⟨2441, 2473, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_252 :
    m9sc_08a_evBoxOk 6 ⟨2473, 2505, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_253 :
    m9sc_08a_evBoxOk 6 ⟨2505, 2537, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_254 :
    m9sc_08a_evBoxOk 6 ⟨2537, 2569, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_255 :
    m9sc_08a_evBoxOk 6 ⟨2569, 2601, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_256 :
    m9sc_08a_evBoxOk 6 ⟨2601, 2633, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_257 :
    m9sc_08a_evBoxOk 6 ⟨2633, 2665, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_258 :
    m9sc_08a_evBoxOk 6 ⟨2665, 2697, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_259 :
    m9sc_08a_evBoxOk 6 ⟨2697, 2729, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_260 :
    m9sc_08a_evBoxOk 6 ⟨2729, 2761, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_261 :
    m9sc_08a_evBoxOk 6 ⟨2761, 2825, 128, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_262 :
    m9sc_08a_evBoxOk 6 ⟨2825, 2889, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_263 :
    m9sc_08a_evBoxOk 6 ⟨2889, 2953, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_264 :
    m9sc_08a_evBoxOk 6 ⟨2953, 3017, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_265 :
    m9sc_08a_evBoxOk 6 ⟨3017, 3081, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_266 :
    m9sc_08a_evBoxOk 6 ⟨3081, 3145, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_267 :
    m9sc_08a_evBoxOk 6 ⟨3145, 3209, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_268 :
    m9sc_08a_evBoxOk 6 ⟨3209, 3273, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_269 :
    m9sc_08a_evBoxOk 6 ⟨3273, 3337, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_270 :
    m9sc_08a_evBoxOk 6 ⟨3337, 3401, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_271 :
    m9sc_08a_evBoxOk 6 ⟨3401, 3465, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_272 :
    m9sc_08a_evBoxOk 6 ⟨3465, 3529, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_273 :
    m9sc_08a_evBoxOk 6 ⟨3529, 3593, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_274 :
    m9sc_08a_evBoxOk 6 ⟨3593, 3657, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_275 :
    m9sc_08a_evBoxOk 6 ⟨3657, 3721, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_276 :
    m9sc_08a_evBoxOk 6 ⟨3721, 3785, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_277 :
    m9sc_08a_evBoxOk 6 ⟨3785, 3849, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_278 :
    m9sc_08a_evBoxOk 6 ⟨3849, 3913, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_279 :
    m9sc_08a_evBoxOk 6 ⟨3913, 3977, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_280 :
    m9sc_08a_evBoxOk 6 ⟨3977, 4041, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_281 :
    m9sc_08a_evBoxOk 6 ⟨4041, 4105, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_282 :
    m9sc_08a_evBoxOk 6 ⟨4105, 4169, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_283 :
    m9sc_08a_evBoxOk 6 ⟨4169, 4233, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_284 :
    m9sc_08a_evBoxOk 6 ⟨4233, 4361, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_285 :
    m9sc_08a_evBoxOk 6 ⟨4361, 4489, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_286 :
    m9sc_08a_evBoxOk 6 ⟨4489, 4617, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_287 :
    m9sc_08a_evBoxOk 6 ⟨4617, 4745, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_288 :
    m9sc_08a_evBoxOk 6 ⟨4745, 4873, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_289 :
    m9sc_08a_evBoxOk 6 ⟨4873, 5001, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_290 :
    m9sc_08a_evBoxOk 6 ⟨5001, 5129, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_291 :
    m9sc_08a_evBoxOk 6 ⟨5129, 5257, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_292 :
    m9sc_08a_evBoxOk 6 ⟨5257, 5385, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_293 :
    m9sc_08a_evBoxOk 6 ⟨5385, 5513, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_294 :
    m9sc_08a_evBoxOk 6 ⟨5513, 5641, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_295 :
    m9sc_08a_evBoxOk 6 ⟨5641, 5769, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_296 :
    m9sc_08a_evBoxOk 6 ⟨5769, 5897, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_297 :
    m9sc_08a_evBoxOk 6 ⟨11794, 12041, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_298 :
    m9sc_08a_evBoxOk 6 ⟨12041, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sc_08a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      555 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      7 1 (m9sc_08a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_59 <|
  hr
private theorem m9sc_08a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      1268 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      555 64 (m9sc_08a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_119 <|
  hr
private theorem m9sc_08a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      1421 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      1268 128 (m9sc_08a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_179 <|
  hr
private theorem m9sc_08a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      2089 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      1421 128 (m9sc_08a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_239 <|
  hr
private theorem m9sc_08a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      2089 128 m9sc_08a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sc_08a_ev6_298 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sc_08a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08a_m11 m9sc_08a_m12 m9sc_08a_m22
      m9sc_08a_m11Col m9sc_08a_m12Col m9sc_08a_m22Col
      m9sc_08a_hsI m9sc_08a_hσI m9sc_08a_heI
      6 48 1
      7 1 m9sc_08a_ev6_boxes = true :=
  m9sc_08a_ev6_ok_s0 <|
  m9sc_08a_ev6_ok_s1 <|
  m9sc_08a_ev6_ok_s2 <|
  m9sc_08a_ev6_ok_s3 <|
  m9sc_08a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
