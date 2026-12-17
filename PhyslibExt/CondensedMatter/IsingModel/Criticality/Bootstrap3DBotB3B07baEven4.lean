/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07baCore

/-!
# Mixed Even Chunk 4 for `[0.517,0.5184]x[1.305,1.3065]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b3b_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_07ba_ev8_0 :
    b3b_07ba_evBoxOk 8 ⟨288, 289, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_1 :
    b3b_07ba_evBoxOk 8 ⟨289, 290, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_2 :
    b3b_07ba_evBoxOk 8 ⟨145, 146, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_3 :
    b3b_07ba_evBoxOk 8 ⟨146, 147, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_4 :
    b3b_07ba_evBoxOk 8 ⟨147, 148, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_5 :
    b3b_07ba_evBoxOk 8 ⟨148, 149, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_6 :
    b3b_07ba_evBoxOk 8 ⟨149, 150, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_7 :
    b3b_07ba_evBoxOk 8 ⟨150, 151, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_8 :
    b3b_07ba_evBoxOk 8 ⟨151, 152, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_9 :
    b3b_07ba_evBoxOk 8 ⟨152, 153, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_10 :
    b3b_07ba_evBoxOk 8 ⟨153, 154, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_11 :
    b3b_07ba_evBoxOk 8 ⟨154, 155, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_12 :
    b3b_07ba_evBoxOk 8 ⟨155, 156, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_13 :
    b3b_07ba_evBoxOk 8 ⟨156, 157, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_14 :
    b3b_07ba_evBoxOk 8 ⟨157, 158, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_15 :
    b3b_07ba_evBoxOk 8 ⟨158, 159, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_16 :
    b3b_07ba_evBoxOk 8 ⟨159, 160, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_17 :
    b3b_07ba_evBoxOk 8 ⟨320, 321, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_18 :
    b3b_07ba_evBoxOk 8 ⟨321, 322, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_19 :
    b3b_07ba_evBoxOk 8 ⟨322, 323, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_20 :
    b3b_07ba_evBoxOk 8 ⟨323, 324, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_21 :
    b3b_07ba_evBoxOk 8 ⟨324, 325, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_22 :
    b3b_07ba_evBoxOk 8 ⟨325, 326, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_23 :
    b3b_07ba_evBoxOk 8 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_24 :
    b3b_07ba_evBoxOk 8 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_25 :
    b3b_07ba_evBoxOk 8 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_26 :
    b3b_07ba_evBoxOk 8 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_27 :
    b3b_07ba_evBoxOk 8 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_28 :
    b3b_07ba_evBoxOk 8 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_29 :
    b3b_07ba_evBoxOk 8 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_30 :
    b3b_07ba_evBoxOk 8 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_31 :
    b3b_07ba_evBoxOk 8 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_32 :
    b3b_07ba_evBoxOk 8 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_33 :
    b3b_07ba_evBoxOk 8 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_34 :
    b3b_07ba_evBoxOk 8 ⟨337, 338, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_35 :
    b3b_07ba_evBoxOk 8 ⟨338, 339, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_36 :
    b3b_07ba_evBoxOk 8 ⟨339, 340, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_37 :
    b3b_07ba_evBoxOk 8 ⟨340, 341, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_38 :
    b3b_07ba_evBoxOk 8 ⟨341, 342, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_39 :
    b3b_07ba_evBoxOk 8 ⟨342, 343, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_40 :
    b3b_07ba_evBoxOk 8 ⟨343, 345, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_41 :
    b3b_07ba_evBoxOk 8 ⟨345, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_42 :
    b3b_07ba_evBoxOk 8 ⟨347, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_43 :
    b3b_07ba_evBoxOk 8 ⟨349, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_44 :
    b3b_07ba_evBoxOk 8 ⟨351, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_45 :
    b3b_07ba_evBoxOk 8 ⟨353, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_46 :
    b3b_07ba_evBoxOk 8 ⟨355, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_47 :
    b3b_07ba_evBoxOk 8 ⟨357, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_48 :
    b3b_07ba_evBoxOk 8 ⟨359, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_49 :
    b3b_07ba_evBoxOk 8 ⟨361, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_50 :
    b3b_07ba_evBoxOk 8 ⟨363, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_51 :
    b3b_07ba_evBoxOk 8 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_52 :
    b3b_07ba_evBoxOk 8 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_53 :
    b3b_07ba_evBoxOk 8 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_54 :
    b3b_07ba_evBoxOk 8 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_55 :
    b3b_07ba_evBoxOk 8 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_56 :
    b3b_07ba_evBoxOk 8 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_57 :
    b3b_07ba_evBoxOk 8 ⟨377, 381, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_58 :
    b3b_07ba_evBoxOk 8 ⟨381, 385, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_59 :
    b3b_07ba_evBoxOk 8 ⟨385, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_60 :
    b3b_07ba_evBoxOk 8 ⟨389, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_61 :
    b3b_07ba_evBoxOk 8 ⟨393, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_62 :
    b3b_07ba_evBoxOk 8 ⟨397, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_63 :
    b3b_07ba_evBoxOk 8 ⟨401, 405, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_64 :
    b3b_07ba_evBoxOk 8 ⟨405, 409, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_65 :
    b3b_07ba_evBoxOk 8 ⟨409, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_66 :
    b3b_07ba_evBoxOk 8 ⟨413, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_67 :
    b3b_07ba_evBoxOk 8 ⟨417, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_68 :
    b3b_07ba_evBoxOk 8 ⟨421, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_69 :
    b3b_07ba_evBoxOk 8 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_70 :
    b3b_07ba_evBoxOk 8 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_71 :
    b3b_07ba_evBoxOk 8 ⟨433, 437, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_72 :
    b3b_07ba_evBoxOk 8 ⟨437, 441, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_73 :
    b3b_07ba_evBoxOk 8 ⟨441, 445, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_74 :
    b3b_07ba_evBoxOk 8 ⟨445, 449, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_75 :
    b3b_07ba_evBoxOk 8 ⟨449, 453, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_76 :
    b3b_07ba_evBoxOk 8 ⟨453, 457, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_77 :
    b3b_07ba_evBoxOk 8 ⟨457, 461, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_78 :
    b3b_07ba_evBoxOk 8 ⟨461, 465, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_79 :
    b3b_07ba_evBoxOk 8 ⟨465, 469, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_80 :
    b3b_07ba_evBoxOk 8 ⟨469, 477, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_81 :
    b3b_07ba_evBoxOk 8 ⟨477, 485, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_82 :
    b3b_07ba_evBoxOk 8 ⟨485, 493, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_83 :
    b3b_07ba_evBoxOk 8 ⟨493, 501, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_84 :
    b3b_07ba_evBoxOk 8 ⟨501, 509, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_85 :
    b3b_07ba_evBoxOk 8 ⟨509, 517, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_86 :
    b3b_07ba_evBoxOk 8 ⟨517, 525, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_87 :
    b3b_07ba_evBoxOk 8 ⟨525, 533, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_88 :
    b3b_07ba_evBoxOk 8 ⟨533, 541, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_89 :
    b3b_07ba_evBoxOk 8 ⟨541, 549, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_90 :
    b3b_07ba_evBoxOk 8 ⟨549, 557, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_91 :
    b3b_07ba_evBoxOk 8 ⟨557, 565, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_92 :
    b3b_07ba_evBoxOk 8 ⟨565, 573, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_93 :
    b3b_07ba_evBoxOk 8 ⟨573, 581, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_94 :
    b3b_07ba_evBoxOk 8 ⟨581, 589, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_95 :
    b3b_07ba_evBoxOk 8 ⟨589, 597, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_96 :
    b3b_07ba_evBoxOk 8 ⟨597, 605, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_97 :
    b3b_07ba_evBoxOk 8 ⟨605, 613, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_98 :
    b3b_07ba_evBoxOk 8 ⟨613, 621, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_99 :
    b3b_07ba_evBoxOk 8 ⟨621, 629, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_100 :
    b3b_07ba_evBoxOk 8 ⟨629, 645, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_101 :
    b3b_07ba_evBoxOk 8 ⟨645, 661, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_102 :
    b3b_07ba_evBoxOk 8 ⟨661, 677, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_103 :
    b3b_07ba_evBoxOk 8 ⟨677, 693, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_104 :
    b3b_07ba_evBoxOk 8 ⟨693, 709, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_105 :
    b3b_07ba_evBoxOk 8 ⟨709, 725, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_106 :
    b3b_07ba_evBoxOk 8 ⟨725, 741, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_107 :
    b3b_07ba_evBoxOk 8 ⟨741, 757, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_108 :
    b3b_07ba_evBoxOk 8 ⟨757, 773, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_109 :
    b3b_07ba_evBoxOk 8 ⟨773, 789, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_110 :
    b3b_07ba_evBoxOk 8 ⟨789, 805, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_111 :
    b3b_07ba_evBoxOk 8 ⟨805, 821, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_112 :
    b3b_07ba_evBoxOk 8 ⟨821, 837, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_113 :
    b3b_07ba_evBoxOk 8 ⟨837, 853, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_114 :
    b3b_07ba_evBoxOk 8 ⟨853, 869, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_115 :
    b3b_07ba_evBoxOk 8 ⟨869, 885, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_116 :
    b3b_07ba_evBoxOk 8 ⟨885, 901, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_117 :
    b3b_07ba_evBoxOk 8 ⟨901, 917, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_118 :
    b3b_07ba_evBoxOk 8 ⟨917, 949, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_119 :
    b3b_07ba_evBoxOk 8 ⟨949, 981, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_120 :
    b3b_07ba_evBoxOk 8 ⟨981, 1013, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_121 :
    b3b_07ba_evBoxOk 8 ⟨1013, 1045, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_122 :
    b3b_07ba_evBoxOk 8 ⟨1045, 1077, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_123 :
    b3b_07ba_evBoxOk 8 ⟨1077, 1109, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_124 :
    b3b_07ba_evBoxOk 8 ⟨1109, 1141, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_125 :
    b3b_07ba_evBoxOk 8 ⟨1141, 1173, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_126 :
    b3b_07ba_evBoxOk 8 ⟨1173, 1205, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_127 :
    b3b_07ba_evBoxOk 8 ⟨1205, 1237, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_128 :
    b3b_07ba_evBoxOk 8 ⟨1237, 1269, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_129 :
    b3b_07ba_evBoxOk 8 ⟨1269, 1301, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_130 :
    b3b_07ba_evBoxOk 8 ⟨1301, 1333, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_131 :
    b3b_07ba_evBoxOk 8 ⟨1333, 1365, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_132 :
    b3b_07ba_evBoxOk 8 ⟨1365, 1397, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_133 :
    b3b_07ba_evBoxOk 8 ⟨1397, 1429, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_134 :
    b3b_07ba_evBoxOk 8 ⟨1429, 1461, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_135 :
    b3b_07ba_evBoxOk 8 ⟨1461, 1493, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_136 :
    b3b_07ba_evBoxOk 8 ⟨1493, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_07ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      389 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      9 1 (b3b_07ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_59 <|
  hr
private theorem b3b_07ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      981 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      389 32 (b3b_07ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_119 <|
  hr
private theorem b3b_07ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      981 32 b3b_07ba_ev8_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_07ba_ev8_136 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3b_07ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ba_m11 b3b_07ba_m12 b3b_07ba_m22
      b3b_07ba_m11Col b3b_07ba_m12Col b3b_07ba_m22Col
      b3b_07ba_hsI b3b_07ba_hσI b3b_07ba_heI
      8 48 1
      9 1 b3b_07ba_ev8_boxes = true :=
  b3b_07ba_ev8_ok_s0 <|
  b3b_07ba_ev8_ok_s1 <|
  b3b_07ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
