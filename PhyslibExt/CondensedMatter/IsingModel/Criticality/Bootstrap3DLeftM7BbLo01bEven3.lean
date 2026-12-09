/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo01bCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.340625,1.3425]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bblo_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_01b_ev6_0 :
    m7bblo_01b_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_1 :
    m7bblo_01b_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_2 :
    m7bblo_01b_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_3 :
    m7bblo_01b_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_4 :
    m7bblo_01b_evBoxOk 6 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_5 :
    m7bblo_01b_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_6 :
    m7bblo_01b_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_7 :
    m7bblo_01b_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_8 :
    m7bblo_01b_evBoxOk 6 ⟨461, 463, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_9 :
    m7bblo_01b_evBoxOk 6 ⟨463, 465, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_10 :
    m7bblo_01b_evBoxOk 6 ⟨465, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_11 :
    m7bblo_01b_evBoxOk 6 ⟨469, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_12 :
    m7bblo_01b_evBoxOk 6 ⟨473, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_13 :
    m7bblo_01b_evBoxOk 6 ⟨477, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_14 :
    m7bblo_01b_evBoxOk 6 ⟨481, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_15 :
    m7bblo_01b_evBoxOk 6 ⟨485, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_16 :
    m7bblo_01b_evBoxOk 6 ⟨489, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_17 :
    m7bblo_01b_evBoxOk 6 ⟨493, 497, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_18 :
    m7bblo_01b_evBoxOk 6 ⟨497, 501, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_19 :
    m7bblo_01b_evBoxOk 6 ⟨501, 505, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_20 :
    m7bblo_01b_evBoxOk 6 ⟨505, 509, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_21 :
    m7bblo_01b_evBoxOk 6 ⟨509, 513, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_22 :
    m7bblo_01b_evBoxOk 6 ⟨513, 517, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_23 :
    m7bblo_01b_evBoxOk 6 ⟨517, 521, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_24 :
    m7bblo_01b_evBoxOk 6 ⟨521, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_25 :
    m7bblo_01b_evBoxOk 6 ⟨525, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_26 :
    m7bblo_01b_evBoxOk 6 ⟨529, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_27 :
    m7bblo_01b_evBoxOk 6 ⟨533, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_28 :
    m7bblo_01b_evBoxOk 6 ⟨537, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_29 :
    m7bblo_01b_evBoxOk 6 ⟨541, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_30 :
    m7bblo_01b_evBoxOk 6 ⟨545, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_31 :
    m7bblo_01b_evBoxOk 6 ⟨549, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_32 :
    m7bblo_01b_evBoxOk 6 ⟨553, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_33 :
    m7bblo_01b_evBoxOk 6 ⟨557, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_34 :
    m7bblo_01b_evBoxOk 6 ⟨561, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_35 :
    m7bblo_01b_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_36 :
    m7bblo_01b_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_37 :
    m7bblo_01b_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_38 :
    m7bblo_01b_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_39 :
    m7bblo_01b_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_40 :
    m7bblo_01b_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_41 :
    m7bblo_01b_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_42 :
    m7bblo_01b_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_43 :
    m7bblo_01b_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_44 :
    m7bblo_01b_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_45 :
    m7bblo_01b_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_46 :
    m7bblo_01b_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_47 :
    m7bblo_01b_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_48 :
    m7bblo_01b_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_49 :
    m7bblo_01b_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_50 :
    m7bblo_01b_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_51 :
    m7bblo_01b_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_52 :
    m7bblo_01b_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_53 :
    m7bblo_01b_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_54 :
    m7bblo_01b_evBoxOk 6 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_55 :
    m7bblo_01b_evBoxOk 6 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_56 :
    m7bblo_01b_evBoxOk 6 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_57 :
    m7bblo_01b_evBoxOk 6 ⟨609, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_58 :
    m7bblo_01b_evBoxOk 6 ⟨611, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_59 :
    m7bblo_01b_evBoxOk 6 ⟨613, 615, 64, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_60 :
    m7bblo_01b_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_61 :
    m7bblo_01b_evBoxOk 6 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_62 :
    m7bblo_01b_evBoxOk 6 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_63 :
    m7bblo_01b_evBoxOk 6 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_64 :
    m7bblo_01b_evBoxOk 6 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_65 :
    m7bblo_01b_evBoxOk 6 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_66 :
    m7bblo_01b_evBoxOk 6 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_67 :
    m7bblo_01b_evBoxOk 6 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_68 :
    m7bblo_01b_evBoxOk 6 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_69 :
    m7bblo_01b_evBoxOk 6 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_70 :
    m7bblo_01b_evBoxOk 6 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_71 :
    m7bblo_01b_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_72 :
    m7bblo_01b_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_73 :
    m7bblo_01b_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_74 :
    m7bblo_01b_evBoxOk 6 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_75 :
    m7bblo_01b_evBoxOk 6 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_76 :
    m7bblo_01b_evBoxOk 6 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_77 :
    m7bblo_01b_evBoxOk 6 ⟨316, 317, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_78 :
    m7bblo_01b_evBoxOk 6 ⟨317, 318, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_79 :
    m7bblo_01b_evBoxOk 6 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_80 :
    m7bblo_01b_evBoxOk 6 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_81 :
    m7bblo_01b_evBoxOk 6 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_82 :
    m7bblo_01b_evBoxOk 6 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_83 :
    m7bblo_01b_evBoxOk 6 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_84 :
    m7bblo_01b_evBoxOk 6 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_85 :
    m7bblo_01b_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_86 :
    m7bblo_01b_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_87 :
    m7bblo_01b_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_88 :
    m7bblo_01b_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_89 :
    m7bblo_01b_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_90 :
    m7bblo_01b_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_91 :
    m7bblo_01b_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_92 :
    m7bblo_01b_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_93 :
    m7bblo_01b_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_94 :
    m7bblo_01b_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_95 :
    m7bblo_01b_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_96 :
    m7bblo_01b_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_97 :
    m7bblo_01b_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_98 :
    m7bblo_01b_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_99 :
    m7bblo_01b_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_100 :
    m7bblo_01b_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_101 :
    m7bblo_01b_evBoxOk 6 ⟨340, 341, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_102 :
    m7bblo_01b_evBoxOk 6 ⟨341, 342, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_103 :
    m7bblo_01b_evBoxOk 6 ⟨171, 172, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_104 :
    m7bblo_01b_evBoxOk 6 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_105 :
    m7bblo_01b_evBoxOk 6 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_106 :
    m7bblo_01b_evBoxOk 6 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_107 :
    m7bblo_01b_evBoxOk 6 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_108 :
    m7bblo_01b_evBoxOk 6 ⟨176, 177, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_109 :
    m7bblo_01b_evBoxOk 6 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_110 :
    m7bblo_01b_evBoxOk 6 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_111 :
    m7bblo_01b_evBoxOk 6 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_112 :
    m7bblo_01b_evBoxOk 6 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_113 :
    m7bblo_01b_evBoxOk 6 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_114 :
    m7bblo_01b_evBoxOk 6 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_115 :
    m7bblo_01b_evBoxOk 6 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_116 :
    m7bblo_01b_evBoxOk 6 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_117 :
    m7bblo_01b_evBoxOk 6 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_118 :
    m7bblo_01b_evBoxOk 6 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_119 :
    m7bblo_01b_evBoxOk 6 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_120 :
    m7bblo_01b_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_121 :
    m7bblo_01b_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_122 :
    m7bblo_01b_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_123 :
    m7bblo_01b_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_124 :
    m7bblo_01b_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_125 :
    m7bblo_01b_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_126 :
    m7bblo_01b_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_127 :
    m7bblo_01b_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_128 :
    m7bblo_01b_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_129 :
    m7bblo_01b_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_130 :
    m7bblo_01b_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_131 :
    m7bblo_01b_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_132 :
    m7bblo_01b_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_133 :
    m7bblo_01b_evBoxOk 6 ⟨201, 203, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_134 :
    m7bblo_01b_evBoxOk 6 ⟨203, 205, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_135 :
    m7bblo_01b_evBoxOk 6 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_136 :
    m7bblo_01b_evBoxOk 6 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_137 :
    m7bblo_01b_evBoxOk 6 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_138 :
    m7bblo_01b_evBoxOk 6 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_139 :
    m7bblo_01b_evBoxOk 6 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_140 :
    m7bblo_01b_evBoxOk 6 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_141 :
    m7bblo_01b_evBoxOk 6 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_142 :
    m7bblo_01b_evBoxOk 6 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_143 :
    m7bblo_01b_evBoxOk 6 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_144 :
    m7bblo_01b_evBoxOk 6 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_145 :
    m7bblo_01b_evBoxOk 6 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_146 :
    m7bblo_01b_evBoxOk 6 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_147 :
    m7bblo_01b_evBoxOk 6 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_148 :
    m7bblo_01b_evBoxOk 6 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_149 :
    m7bblo_01b_evBoxOk 6 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_150 :
    m7bblo_01b_evBoxOk 6 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_151 :
    m7bblo_01b_evBoxOk 6 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_152 :
    m7bblo_01b_evBoxOk 6 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_153 :
    m7bblo_01b_evBoxOk 6 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_154 :
    m7bblo_01b_evBoxOk 6 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_155 :
    m7bblo_01b_evBoxOk 6 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_156 :
    m7bblo_01b_evBoxOk 6 ⟨247, 251, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_157 :
    m7bblo_01b_evBoxOk 6 ⟨251, 255, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_158 :
    m7bblo_01b_evBoxOk 6 ⟨255, 259, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_159 :
    m7bblo_01b_evBoxOk 6 ⟨259, 263, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_160 :
    m7bblo_01b_evBoxOk 6 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_161 :
    m7bblo_01b_evBoxOk 6 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_162 :
    m7bblo_01b_evBoxOk 6 ⟨271, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_163 :
    m7bblo_01b_evBoxOk 6 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_164 :
    m7bblo_01b_evBoxOk 6 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_165 :
    m7bblo_01b_evBoxOk 6 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_166 :
    m7bblo_01b_evBoxOk 6 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_167 :
    m7bblo_01b_evBoxOk 6 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_168 :
    m7bblo_01b_evBoxOk 6 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_169 :
    m7bblo_01b_evBoxOk 6 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_170 :
    m7bblo_01b_evBoxOk 6 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_171 :
    m7bblo_01b_evBoxOk 6 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_172 :
    m7bblo_01b_evBoxOk 6 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_173 :
    m7bblo_01b_evBoxOk 6 ⟨315, 323, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_174 :
    m7bblo_01b_evBoxOk 6 ⟨323, 331, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_175 :
    m7bblo_01b_evBoxOk 6 ⟨331, 339, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_176 :
    m7bblo_01b_evBoxOk 6 ⟨339, 347, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_177 :
    m7bblo_01b_evBoxOk 6 ⟨347, 355, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_178 :
    m7bblo_01b_evBoxOk 6 ⟨355, 363, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_179 :
    m7bblo_01b_evBoxOk 6 ⟨363, 371, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_180 :
    m7bblo_01b_evBoxOk 6 ⟨371, 379, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_181 :
    m7bblo_01b_evBoxOk 6 ⟨379, 387, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_182 :
    m7bblo_01b_evBoxOk 6 ⟨387, 395, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_183 :
    m7bblo_01b_evBoxOk 6 ⟨395, 403, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_184 :
    m7bblo_01b_evBoxOk 6 ⟨403, 411, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_185 :
    m7bblo_01b_evBoxOk 6 ⟨411, 419, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_186 :
    m7bblo_01b_evBoxOk 6 ⟨419, 427, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_187 :
    m7bblo_01b_evBoxOk 6 ⟨427, 435, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_188 :
    m7bblo_01b_evBoxOk 6 ⟨435, 443, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_189 :
    m7bblo_01b_evBoxOk 6 ⟨443, 451, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_190 :
    m7bblo_01b_evBoxOk 6 ⟨451, 467, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_191 :
    m7bblo_01b_evBoxOk 6 ⟨467, 483, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_192 :
    m7bblo_01b_evBoxOk 6 ⟨483, 499, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_193 :
    m7bblo_01b_evBoxOk 6 ⟨499, 515, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_194 :
    m7bblo_01b_evBoxOk 6 ⟨515, 531, 16, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_195 :
    m7bblo_01b_evBoxOk 6 ⟨531, 547, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_196 :
    m7bblo_01b_evBoxOk 6 ⟨547, 563, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_197 :
    m7bblo_01b_evBoxOk 6 ⟨563, 579, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_198 :
    m7bblo_01b_evBoxOk 6 ⟨579, 595, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_199 :
    m7bblo_01b_evBoxOk 6 ⟨595, 611, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_200 :
    m7bblo_01b_evBoxOk 6 ⟨611, 627, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_201 :
    m7bblo_01b_evBoxOk 6 ⟨627, 643, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_202 :
    m7bblo_01b_evBoxOk 6 ⟨643, 659, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_203 :
    m7bblo_01b_evBoxOk 6 ⟨659, 675, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_204 :
    m7bblo_01b_evBoxOk 6 ⟨675, 691, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_205 :
    m7bblo_01b_evBoxOk 6 ⟨691, 707, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_206 :
    m7bblo_01b_evBoxOk 6 ⟨707, 723, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_207 :
    m7bblo_01b_evBoxOk 6 ⟨723, 739, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_208 :
    m7bblo_01b_evBoxOk 6 ⟨739, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      615 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      7 1 (m7bblo_01b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_59 <|
  hr
private theorem m7bblo_01b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      188 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      615 64 (m7bblo_01b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_119 <|
  hr
private theorem m7bblo_01b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      371 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      188 16 (m7bblo_01b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_179 <|
  hr
private theorem m7bblo_01b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      371 16 m7bblo_01b_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01b_ev6_208 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_01b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01b_m11 m7bblo_01b_m12 m7bblo_01b_m22
      m7bblo_01b_m11Col m7bblo_01b_m12Col m7bblo_01b_m22Col
      m7bblo_01b_hsI m7bblo_01b_hσI m7bblo_01b_heI
      6 48 1
      7 1 m7bblo_01b_ev6_boxes = true :=
  m7bblo_01b_ev6_ok_s0 <|
  m7bblo_01b_ev6_ok_s1 <|
  m7bblo_01b_ev6_ok_s2 <|
  m7bblo_01b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
