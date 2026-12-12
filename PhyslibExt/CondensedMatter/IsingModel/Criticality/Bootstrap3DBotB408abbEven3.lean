/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408abbCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.5184]x[1.36125,1.3625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_08abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_08abb_ev6_0 :
    b4_08abb_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_1 :
    b4_08abb_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_2 :
    b4_08abb_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_3 :
    b4_08abb_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_4 :
    b4_08abb_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_5 :
    b4_08abb_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_6 :
    b4_08abb_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_7 :
    b4_08abb_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_8 :
    b4_08abb_evBoxOk 6 ⟨455, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_9 :
    b4_08abb_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_10 :
    b4_08abb_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_11 :
    b4_08abb_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_12 :
    b4_08abb_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_13 :
    b4_08abb_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_14 :
    b4_08abb_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_15 :
    b4_08abb_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_16 :
    b4_08abb_evBoxOk 6 ⟨471, 473, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_17 :
    b4_08abb_evBoxOk 6 ⟨473, 475, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_18 :
    b4_08abb_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_19 :
    b4_08abb_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_20 :
    b4_08abb_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_21 :
    b4_08abb_evBoxOk 6 ⟨481, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_22 :
    b4_08abb_evBoxOk 6 ⟨483, 485, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_23 :
    b4_08abb_evBoxOk 6 ⟨485, 487, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_24 :
    b4_08abb_evBoxOk 6 ⟨487, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_25 :
    b4_08abb_evBoxOk 6 ⟨491, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_26 :
    b4_08abb_evBoxOk 6 ⟨495, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_27 :
    b4_08abb_evBoxOk 6 ⟨499, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_28 :
    b4_08abb_evBoxOk 6 ⟨503, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_29 :
    b4_08abb_evBoxOk 6 ⟨507, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_30 :
    b4_08abb_evBoxOk 6 ⟨511, 515, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_31 :
    b4_08abb_evBoxOk 6 ⟨515, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_32 :
    b4_08abb_evBoxOk 6 ⟨519, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_33 :
    b4_08abb_evBoxOk 6 ⟨523, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_34 :
    b4_08abb_evBoxOk 6 ⟨527, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_35 :
    b4_08abb_evBoxOk 6 ⟨531, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_36 :
    b4_08abb_evBoxOk 6 ⟨535, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_37 :
    b4_08abb_evBoxOk 6 ⟨539, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_38 :
    b4_08abb_evBoxOk 6 ⟨543, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_39 :
    b4_08abb_evBoxOk 6 ⟨547, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_40 :
    b4_08abb_evBoxOk 6 ⟨551, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_41 :
    b4_08abb_evBoxOk 6 ⟨555, 557, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_42 :
    b4_08abb_evBoxOk 6 ⟨557, 559, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_43 :
    b4_08abb_evBoxOk 6 ⟨559, 561, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_44 :
    b4_08abb_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_45 :
    b4_08abb_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_46 :
    b4_08abb_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_47 :
    b4_08abb_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_48 :
    b4_08abb_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_49 :
    b4_08abb_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_50 :
    b4_08abb_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_51 :
    b4_08abb_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_52 :
    b4_08abb_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_53 :
    b4_08abb_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_54 :
    b4_08abb_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_55 :
    b4_08abb_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_56 :
    b4_08abb_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_57 :
    b4_08abb_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_58 :
    b4_08abb_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_59 :
    b4_08abb_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_60 :
    b4_08abb_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_61 :
    b4_08abb_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_62 :
    b4_08abb_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_63 :
    b4_08abb_evBoxOk 6 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_64 :
    b4_08abb_evBoxOk 6 ⟨601, 603, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_65 :
    b4_08abb_evBoxOk 6 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_66 :
    b4_08abb_evBoxOk 6 ⟨605, 607, 64, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_67 :
    b4_08abb_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_68 :
    b4_08abb_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_69 :
    b4_08abb_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_70 :
    b4_08abb_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_71 :
    b4_08abb_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_72 :
    b4_08abb_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_73 :
    b4_08abb_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_74 :
    b4_08abb_evBoxOk 6 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_75 :
    b4_08abb_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_76 :
    b4_08abb_evBoxOk 6 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_77 :
    b4_08abb_evBoxOk 6 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_78 :
    b4_08abb_evBoxOk 6 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_79 :
    b4_08abb_evBoxOk 6 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_80 :
    b4_08abb_evBoxOk 6 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_81 :
    b4_08abb_evBoxOk 6 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_82 :
    b4_08abb_evBoxOk 6 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_83 :
    b4_08abb_evBoxOk 6 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_84 :
    b4_08abb_evBoxOk 6 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_85 :
    b4_08abb_evBoxOk 6 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_86 :
    b4_08abb_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_87 :
    b4_08abb_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_88 :
    b4_08abb_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_89 :
    b4_08abb_evBoxOk 6 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_90 :
    b4_08abb_evBoxOk 6 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_91 :
    b4_08abb_evBoxOk 6 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_92 :
    b4_08abb_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_93 :
    b4_08abb_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_94 :
    b4_08abb_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_95 :
    b4_08abb_evBoxOk 6 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_96 :
    b4_08abb_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_97 :
    b4_08abb_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_98 :
    b4_08abb_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_99 :
    b4_08abb_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_100 :
    b4_08abb_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_101 :
    b4_08abb_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_102 :
    b4_08abb_evBoxOk 6 ⟨321, 322, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_103 :
    b4_08abb_evBoxOk 6 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_104 :
    b4_08abb_evBoxOk 6 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_105 :
    b4_08abb_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_106 :
    b4_08abb_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_107 :
    b4_08abb_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_108 :
    b4_08abb_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_109 :
    b4_08abb_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_110 :
    b4_08abb_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_111 :
    b4_08abb_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_112 :
    b4_08abb_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_113 :
    b4_08abb_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_114 :
    b4_08abb_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_115 :
    b4_08abb_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_116 :
    b4_08abb_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_117 :
    b4_08abb_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_118 :
    b4_08abb_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_119 :
    b4_08abb_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_120 :
    b4_08abb_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_121 :
    b4_08abb_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_122 :
    b4_08abb_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_123 :
    b4_08abb_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_124 :
    b4_08abb_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_125 :
    b4_08abb_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_126 :
    b4_08abb_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_127 :
    b4_08abb_evBoxOk 6 ⟨346, 347, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_128 :
    b4_08abb_evBoxOk 6 ⟨347, 348, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_129 :
    b4_08abb_evBoxOk 6 ⟨348, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_130 :
    b4_08abb_evBoxOk 6 ⟨349, 350, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_131 :
    b4_08abb_evBoxOk 6 ⟨350, 351, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_132 :
    b4_08abb_evBoxOk 6 ⟨351, 353, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_133 :
    b4_08abb_evBoxOk 6 ⟨353, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_134 :
    b4_08abb_evBoxOk 6 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_135 :
    b4_08abb_evBoxOk 6 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_136 :
    b4_08abb_evBoxOk 6 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_137 :
    b4_08abb_evBoxOk 6 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_138 :
    b4_08abb_evBoxOk 6 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_139 :
    b4_08abb_evBoxOk 6 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_140 :
    b4_08abb_evBoxOk 6 ⟨367, 369, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_141 :
    b4_08abb_evBoxOk 6 ⟨369, 371, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_142 :
    b4_08abb_evBoxOk 6 ⟨371, 373, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_143 :
    b4_08abb_evBoxOk 6 ⟨373, 375, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_144 :
    b4_08abb_evBoxOk 6 ⟨375, 377, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_145 :
    b4_08abb_evBoxOk 6 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_146 :
    b4_08abb_evBoxOk 6 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_147 :
    b4_08abb_evBoxOk 6 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_148 :
    b4_08abb_evBoxOk 6 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_149 :
    b4_08abb_evBoxOk 6 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_150 :
    b4_08abb_evBoxOk 6 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_151 :
    b4_08abb_evBoxOk 6 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_152 :
    b4_08abb_evBoxOk 6 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_153 :
    b4_08abb_evBoxOk 6 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_154 :
    b4_08abb_evBoxOk 6 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_155 :
    b4_08abb_evBoxOk 6 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_156 :
    b4_08abb_evBoxOk 6 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_157 :
    b4_08abb_evBoxOk 6 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_158 :
    b4_08abb_evBoxOk 6 ⟨403, 405, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_159 :
    b4_08abb_evBoxOk 6 ⟨405, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_160 :
    b4_08abb_evBoxOk 6 ⟨407, 409, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_161 :
    b4_08abb_evBoxOk 6 ⟨409, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_162 :
    b4_08abb_evBoxOk 6 ⟨411, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_163 :
    b4_08abb_evBoxOk 6 ⟨413, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_164 :
    b4_08abb_evBoxOk 6 ⟨415, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_165 :
    b4_08abb_evBoxOk 6 ⟨417, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_166 :
    b4_08abb_evBoxOk 6 ⟨419, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_167 :
    b4_08abb_evBoxOk 6 ⟨421, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_168 :
    b4_08abb_evBoxOk 6 ⟨423, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_169 :
    b4_08abb_evBoxOk 6 ⟨425, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_170 :
    b4_08abb_evBoxOk 6 ⟨427, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_171 :
    b4_08abb_evBoxOk 6 ⟨429, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_172 :
    b4_08abb_evBoxOk 6 ⟨431, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_173 :
    b4_08abb_evBoxOk 6 ⟨433, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_174 :
    b4_08abb_evBoxOk 6 ⟨435, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_175 :
    b4_08abb_evBoxOk 6 ⟨437, 441, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_176 :
    b4_08abb_evBoxOk 6 ⟨441, 445, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_177 :
    b4_08abb_evBoxOk 6 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_178 :
    b4_08abb_evBoxOk 6 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_179 :
    b4_08abb_evBoxOk 6 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_180 :
    b4_08abb_evBoxOk 6 ⟨457, 461, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_181 :
    b4_08abb_evBoxOk 6 ⟨461, 465, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_182 :
    b4_08abb_evBoxOk 6 ⟨465, 469, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_183 :
    b4_08abb_evBoxOk 6 ⟨469, 473, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_184 :
    b4_08abb_evBoxOk 6 ⟨473, 477, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_185 :
    b4_08abb_evBoxOk 6 ⟨477, 481, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_186 :
    b4_08abb_evBoxOk 6 ⟨481, 485, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_187 :
    b4_08abb_evBoxOk 6 ⟨485, 489, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_188 :
    b4_08abb_evBoxOk 6 ⟨489, 493, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_189 :
    b4_08abb_evBoxOk 6 ⟨493, 497, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_190 :
    b4_08abb_evBoxOk 6 ⟨497, 501, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_191 :
    b4_08abb_evBoxOk 6 ⟨501, 505, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_192 :
    b4_08abb_evBoxOk 6 ⟨505, 509, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_193 :
    b4_08abb_evBoxOk 6 ⟨509, 513, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_194 :
    b4_08abb_evBoxOk 6 ⟨513, 517, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_195 :
    b4_08abb_evBoxOk 6 ⟨517, 521, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_196 :
    b4_08abb_evBoxOk 6 ⟨521, 525, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_197 :
    b4_08abb_evBoxOk 6 ⟨525, 529, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_198 :
    b4_08abb_evBoxOk 6 ⟨529, 537, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_199 :
    b4_08abb_evBoxOk 6 ⟨537, 545, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_200 :
    b4_08abb_evBoxOk 6 ⟨545, 553, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_201 :
    b4_08abb_evBoxOk 6 ⟨553, 561, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_202 :
    b4_08abb_evBoxOk 6 ⟨561, 569, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_203 :
    b4_08abb_evBoxOk 6 ⟨569, 577, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_204 :
    b4_08abb_evBoxOk 6 ⟨577, 585, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_205 :
    b4_08abb_evBoxOk 6 ⟨585, 593, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_206 :
    b4_08abb_evBoxOk 6 ⟨593, 601, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_207 :
    b4_08abb_evBoxOk 6 ⟨601, 609, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_208 :
    b4_08abb_evBoxOk 6 ⟨609, 617, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_209 :
    b4_08abb_evBoxOk 6 ⟨617, 625, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_210 :
    b4_08abb_evBoxOk 6 ⟨625, 633, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_211 :
    b4_08abb_evBoxOk 6 ⟨633, 641, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_212 :
    b4_08abb_evBoxOk 6 ⟨641, 649, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_213 :
    b4_08abb_evBoxOk 6 ⟨649, 657, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_214 :
    b4_08abb_evBoxOk 6 ⟨657, 665, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_215 :
    b4_08abb_evBoxOk 6 ⟨665, 673, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_216 :
    b4_08abb_evBoxOk 6 ⟨673, 681, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_217 :
    b4_08abb_evBoxOk 6 ⟨681, 689, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_218 :
    b4_08abb_evBoxOk 6 ⟨689, 705, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_219 :
    b4_08abb_evBoxOk 6 ⟨705, 721, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_220 :
    b4_08abb_evBoxOk 6 ⟨721, 737, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_221 :
    b4_08abb_evBoxOk 6 ⟨737, 753, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_222 :
    b4_08abb_evBoxOk 6 ⟨753, 769, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_223 :
    b4_08abb_evBoxOk 6 ⟨769, 785, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_224 :
    b4_08abb_evBoxOk 6 ⟨785, 801, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_225 :
    b4_08abb_evBoxOk 6 ⟨801, 817, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_226 :
    b4_08abb_evBoxOk 6 ⟨817, 833, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_227 :
    b4_08abb_evBoxOk 6 ⟨833, 849, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_228 :
    b4_08abb_evBoxOk 6 ⟨849, 865, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_229 :
    b4_08abb_evBoxOk 6 ⟨865, 881, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_230 :
    b4_08abb_evBoxOk 6 ⟨881, 897, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_231 :
    b4_08abb_evBoxOk 6 ⟨897, 913, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_232 :
    b4_08abb_evBoxOk 6 ⟨913, 929, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_233 :
    b4_08abb_evBoxOk 6 ⟨929, 945, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_234 :
    b4_08abb_evBoxOk 6 ⟨945, 961, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_235 :
    b4_08abb_evBoxOk 6 ⟨961, 977, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_236 :
    b4_08abb_evBoxOk 6 ⟨977, 993, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_237 :
    b4_08abb_evBoxOk 6 ⟨993, 1009, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_238 :
    b4_08abb_evBoxOk 6 ⟨1009, 1041, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_239 :
    b4_08abb_evBoxOk 6 ⟨1041, 1073, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_240 :
    b4_08abb_evBoxOk 6 ⟨1073, 1105, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_241 :
    b4_08abb_evBoxOk 6 ⟨1105, 1137, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_242 :
    b4_08abb_evBoxOk 6 ⟨1137, 1169, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_243 :
    b4_08abb_evBoxOk 6 ⟨1169, 1201, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_244 :
    b4_08abb_evBoxOk 6 ⟨1201, 1233, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_245 :
    b4_08abb_evBoxOk 6 ⟨1233, 1265, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_246 :
    b4_08abb_evBoxOk 6 ⟨1265, 1297, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_247 :
    b4_08abb_evBoxOk 6 ⟨1297, 1329, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_248 :
    b4_08abb_evBoxOk 6 ⟨1329, 1361, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_249 :
    b4_08abb_evBoxOk 6 ⟨1361, 1393, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_250 :
    b4_08abb_evBoxOk 6 ⟨1393, 1425, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_251 :
    b4_08abb_evBoxOk 6 ⟨1425, 1457, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_252 :
    b4_08abb_evBoxOk 6 ⟨1457, 1489, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_253 :
    b4_08abb_evBoxOk 6 ⟨1489, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_08abb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      593 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      7 1 (b4_08abb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_59 <|
  hr
private theorem b4_08abb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      339 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      593 64 (b4_08abb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_119 <|
  hr
private theorem b4_08abb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      457 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      339 32 (b4_08abb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_179 <|
  hr
private theorem b4_08abb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      1073 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      457 32 (b4_08abb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_239 <|
  hr
private theorem b4_08abb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      1073 32 b4_08abb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08abb_ev6_253 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_08abb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08abb_m11 b4_08abb_m12 b4_08abb_m22
      b4_08abb_m11Col b4_08abb_m12Col b4_08abb_m22Col
      b4_08abb_hsI b4_08abb_hσI b4_08abb_heI
      6 48 1
      7 1 b4_08abb_ev6_boxes = true :=
  b4_08abb_ev6_ok_s0 <|
  b4_08abb_ev6_ok_s1 <|
  b4_08abb_ev6_ok_s2 <|
  b4_08abb_ev6_ok_s3 <|
  b4_08abb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
