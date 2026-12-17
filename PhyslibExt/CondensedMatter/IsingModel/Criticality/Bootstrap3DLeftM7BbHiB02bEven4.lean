/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Even Chunk 4 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_ev8_0 :
    m7bbhb_02b_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_1 :
    m7bbhb_02b_evBoxOk 8 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_2 :
    m7bbhb_02b_evBoxOk 8 ⟨579, 581, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_3 :
    m7bbhb_02b_evBoxOk 8 ⟨581, 583, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_4 :
    m7bbhb_02b_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_5 :
    m7bbhb_02b_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_6 :
    m7bbhb_02b_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_7 :
    m7bbhb_02b_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_8 :
    m7bbhb_02b_evBoxOk 8 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_9 :
    m7bbhb_02b_evBoxOk 8 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_10 :
    m7bbhb_02b_evBoxOk 8 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_11 :
    m7bbhb_02b_evBoxOk 8 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_12 :
    m7bbhb_02b_evBoxOk 8 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_13 :
    m7bbhb_02b_evBoxOk 8 ⟨601, 603, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_14 :
    m7bbhb_02b_evBoxOk 8 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_15 :
    m7bbhb_02b_evBoxOk 8 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_16 :
    m7bbhb_02b_evBoxOk 8 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_17 :
    m7bbhb_02b_evBoxOk 8 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_18 :
    m7bbhb_02b_evBoxOk 8 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_19 :
    m7bbhb_02b_evBoxOk 8 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_20 :
    m7bbhb_02b_evBoxOk 8 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_21 :
    m7bbhb_02b_evBoxOk 8 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_22 :
    m7bbhb_02b_evBoxOk 8 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_23 :
    m7bbhb_02b_evBoxOk 8 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_24 :
    m7bbhb_02b_evBoxOk 8 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_25 :
    m7bbhb_02b_evBoxOk 8 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_26 :
    m7bbhb_02b_evBoxOk 8 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_27 :
    m7bbhb_02b_evBoxOk 8 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_28 :
    m7bbhb_02b_evBoxOk 8 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_29 :
    m7bbhb_02b_evBoxOk 8 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_30 :
    m7bbhb_02b_evBoxOk 8 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_31 :
    m7bbhb_02b_evBoxOk 8 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_32 :
    m7bbhb_02b_evBoxOk 8 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_33 :
    m7bbhb_02b_evBoxOk 8 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_34 :
    m7bbhb_02b_evBoxOk 8 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_35 :
    m7bbhb_02b_evBoxOk 8 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_36 :
    m7bbhb_02b_evBoxOk 8 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_37 :
    m7bbhb_02b_evBoxOk 8 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_38 :
    m7bbhb_02b_evBoxOk 8 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_39 :
    m7bbhb_02b_evBoxOk 8 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_40 :
    m7bbhb_02b_evBoxOk 8 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_41 :
    m7bbhb_02b_evBoxOk 8 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_42 :
    m7bbhb_02b_evBoxOk 8 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_43 :
    m7bbhb_02b_evBoxOk 8 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_44 :
    m7bbhb_02b_evBoxOk 8 ⟨663, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_45 :
    m7bbhb_02b_evBoxOk 8 ⟨665, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_46 :
    m7bbhb_02b_evBoxOk 8 ⟨667, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_47 :
    m7bbhb_02b_evBoxOk 8 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_48 :
    m7bbhb_02b_evBoxOk 8 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_49 :
    m7bbhb_02b_evBoxOk 8 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_50 :
    m7bbhb_02b_evBoxOk 8 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_51 :
    m7bbhb_02b_evBoxOk 8 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_52 :
    m7bbhb_02b_evBoxOk 8 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_53 :
    m7bbhb_02b_evBoxOk 8 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_54 :
    m7bbhb_02b_evBoxOk 8 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_55 :
    m7bbhb_02b_evBoxOk 8 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_56 :
    m7bbhb_02b_evBoxOk 8 ⟨339, 340, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_57 :
    m7bbhb_02b_evBoxOk 8 ⟨340, 341, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_58 :
    m7bbhb_02b_evBoxOk 8 ⟨341, 342, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_59 :
    m7bbhb_02b_evBoxOk 8 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_60 :
    m7bbhb_02b_evBoxOk 8 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_61 :
    m7bbhb_02b_evBoxOk 8 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_62 :
    m7bbhb_02b_evBoxOk 8 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_63 :
    m7bbhb_02b_evBoxOk 8 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_64 :
    m7bbhb_02b_evBoxOk 8 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_65 :
    m7bbhb_02b_evBoxOk 8 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_66 :
    m7bbhb_02b_evBoxOk 8 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_67 :
    m7bbhb_02b_evBoxOk 8 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_68 :
    m7bbhb_02b_evBoxOk 8 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_69 :
    m7bbhb_02b_evBoxOk 8 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_70 :
    m7bbhb_02b_evBoxOk 8 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_71 :
    m7bbhb_02b_evBoxOk 8 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_72 :
    m7bbhb_02b_evBoxOk 8 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_73 :
    m7bbhb_02b_evBoxOk 8 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_74 :
    m7bbhb_02b_evBoxOk 8 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_75 :
    m7bbhb_02b_evBoxOk 8 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_76 :
    m7bbhb_02b_evBoxOk 8 ⟨363, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_77 :
    m7bbhb_02b_evBoxOk 8 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_78 :
    m7bbhb_02b_evBoxOk 8 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_79 :
    m7bbhb_02b_evBoxOk 8 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_80 :
    m7bbhb_02b_evBoxOk 8 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_81 :
    m7bbhb_02b_evBoxOk 8 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_82 :
    m7bbhb_02b_evBoxOk 8 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_83 :
    m7bbhb_02b_evBoxOk 8 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_84 :
    m7bbhb_02b_evBoxOk 8 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_85 :
    m7bbhb_02b_evBoxOk 8 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_86 :
    m7bbhb_02b_evBoxOk 8 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_87 :
    m7bbhb_02b_evBoxOk 8 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_88 :
    m7bbhb_02b_evBoxOk 8 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_89 :
    m7bbhb_02b_evBoxOk 8 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_90 :
    m7bbhb_02b_evBoxOk 8 ⟨391, 395, 32, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_91 :
    m7bbhb_02b_evBoxOk 8 ⟨395, 399, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_92 :
    m7bbhb_02b_evBoxOk 8 ⟨399, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_93 :
    m7bbhb_02b_evBoxOk 8 ⟨403, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_94 :
    m7bbhb_02b_evBoxOk 8 ⟨407, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_95 :
    m7bbhb_02b_evBoxOk 8 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_96 :
    m7bbhb_02b_evBoxOk 8 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_97 :
    m7bbhb_02b_evBoxOk 8 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_98 :
    m7bbhb_02b_evBoxOk 8 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_99 :
    m7bbhb_02b_evBoxOk 8 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_100 :
    m7bbhb_02b_evBoxOk 8 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_101 :
    m7bbhb_02b_evBoxOk 8 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_102 :
    m7bbhb_02b_evBoxOk 8 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_103 :
    m7bbhb_02b_evBoxOk 8 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_104 :
    m7bbhb_02b_evBoxOk 8 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_105 :
    m7bbhb_02b_evBoxOk 8 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_106 :
    m7bbhb_02b_evBoxOk 8 ⟨455, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_107 :
    m7bbhb_02b_evBoxOk 8 ⟨459, 463, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_108 :
    m7bbhb_02b_evBoxOk 8 ⟨463, 467, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_109 :
    m7bbhb_02b_evBoxOk 8 ⟨467, 471, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_110 :
    m7bbhb_02b_evBoxOk 8 ⟨471, 475, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_111 :
    m7bbhb_02b_evBoxOk 8 ⟨475, 479, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_112 :
    m7bbhb_02b_evBoxOk 8 ⟨479, 483, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_113 :
    m7bbhb_02b_evBoxOk 8 ⟨483, 487, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_114 :
    m7bbhb_02b_evBoxOk 8 ⟨487, 491, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_115 :
    m7bbhb_02b_evBoxOk 8 ⟨491, 495, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_116 :
    m7bbhb_02b_evBoxOk 8 ⟨495, 499, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_117 :
    m7bbhb_02b_evBoxOk 8 ⟨499, 503, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_118 :
    m7bbhb_02b_evBoxOk 8 ⟨503, 507, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_119 :
    m7bbhb_02b_evBoxOk 8 ⟨507, 511, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_120 :
    m7bbhb_02b_evBoxOk 8 ⟨511, 515, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_121 :
    m7bbhb_02b_evBoxOk 8 ⟨515, 519, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_122 :
    m7bbhb_02b_evBoxOk 8 ⟨519, 523, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_123 :
    m7bbhb_02b_evBoxOk 8 ⟨523, 527, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_124 :
    m7bbhb_02b_evBoxOk 8 ⟨527, 531, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_125 :
    m7bbhb_02b_evBoxOk 8 ⟨531, 535, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_126 :
    m7bbhb_02b_evBoxOk 8 ⟨535, 539, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_127 :
    m7bbhb_02b_evBoxOk 8 ⟨539, 543, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_128 :
    m7bbhb_02b_evBoxOk 8 ⟨543, 551, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_129 :
    m7bbhb_02b_evBoxOk 8 ⟨551, 559, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_130 :
    m7bbhb_02b_evBoxOk 8 ⟨559, 567, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_131 :
    m7bbhb_02b_evBoxOk 8 ⟨567, 575, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_132 :
    m7bbhb_02b_evBoxOk 8 ⟨575, 583, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_133 :
    m7bbhb_02b_evBoxOk 8 ⟨583, 591, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_134 :
    m7bbhb_02b_evBoxOk 8 ⟨591, 599, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_135 :
    m7bbhb_02b_evBoxOk 8 ⟨599, 607, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_136 :
    m7bbhb_02b_evBoxOk 8 ⟨607, 615, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_137 :
    m7bbhb_02b_evBoxOk 8 ⟨615, 623, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_138 :
    m7bbhb_02b_evBoxOk 8 ⟨623, 631, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_139 :
    m7bbhb_02b_evBoxOk 8 ⟨631, 639, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_140 :
    m7bbhb_02b_evBoxOk 8 ⟨639, 647, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_141 :
    m7bbhb_02b_evBoxOk 8 ⟨647, 655, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_142 :
    m7bbhb_02b_evBoxOk 8 ⟨655, 663, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_143 :
    m7bbhb_02b_evBoxOk 8 ⟨663, 671, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_144 :
    m7bbhb_02b_evBoxOk 8 ⟨671, 679, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_145 :
    m7bbhb_02b_evBoxOk 8 ⟨679, 687, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_146 :
    m7bbhb_02b_evBoxOk 8 ⟨687, 695, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_147 :
    m7bbhb_02b_evBoxOk 8 ⟨695, 703, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_148 :
    m7bbhb_02b_evBoxOk 8 ⟨703, 711, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_149 :
    m7bbhb_02b_evBoxOk 8 ⟨711, 719, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_150 :
    m7bbhb_02b_evBoxOk 8 ⟨719, 735, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_151 :
    m7bbhb_02b_evBoxOk 8 ⟨735, 751, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_152 :
    m7bbhb_02b_evBoxOk 8 ⟨751, 767, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_153 :
    m7bbhb_02b_evBoxOk 8 ⟨767, 783, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_154 :
    m7bbhb_02b_evBoxOk 8 ⟨783, 799, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_155 :
    m7bbhb_02b_evBoxOk 8 ⟨799, 815, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_156 :
    m7bbhb_02b_evBoxOk 8 ⟨815, 831, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_157 :
    m7bbhb_02b_evBoxOk 8 ⟨831, 847, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_158 :
    m7bbhb_02b_evBoxOk 8 ⟨847, 863, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_159 :
    m7bbhb_02b_evBoxOk 8 ⟨863, 879, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_160 :
    m7bbhb_02b_evBoxOk 8 ⟨879, 895, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_161 :
    m7bbhb_02b_evBoxOk 8 ⟨895, 911, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_162 :
    m7bbhb_02b_evBoxOk 8 ⟨911, 927, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_163 :
    m7bbhb_02b_evBoxOk 8 ⟨927, 943, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_164 :
    m7bbhb_02b_evBoxOk 8 ⟨943, 959, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_165 :
    m7bbhb_02b_evBoxOk 8 ⟨959, 975, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_166 :
    m7bbhb_02b_evBoxOk 8 ⟨975, 991, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_167 :
    m7bbhb_02b_evBoxOk 8 ⟨991, 1007, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_168 :
    m7bbhb_02b_evBoxOk 8 ⟨1007, 1039, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_169 :
    m7bbhb_02b_evBoxOk 8 ⟨1039, 1071, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_170 :
    m7bbhb_02b_evBoxOk 8 ⟨1071, 1103, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_171 :
    m7bbhb_02b_evBoxOk 8 ⟨1103, 1135, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_172 :
    m7bbhb_02b_evBoxOk 8 ⟨1135, 1167, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_173 :
    m7bbhb_02b_evBoxOk 8 ⟨1167, 1199, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_174 :
    m7bbhb_02b_evBoxOk 8 ⟨1199, 1231, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_175 :
    m7bbhb_02b_evBoxOk 8 ⟨1231, 1263, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_176 :
    m7bbhb_02b_evBoxOk 8 ⟨1263, 1295, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_177 :
    m7bbhb_02b_evBoxOk 8 ⟨1295, 1327, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_178 :
    m7bbhb_02b_evBoxOk 8 ⟨1327, 1359, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_179 :
    m7bbhb_02b_evBoxOk 8 ⟨1359, 1391, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_180 :
    m7bbhb_02b_evBoxOk 8 ⟨1391, 1423, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_181 :
    m7bbhb_02b_evBoxOk 8 ⟨1423, 1455, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_182 :
    m7bbhb_02b_evBoxOk 8 ⟨1455, 1487, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_183 :
    m7bbhb_02b_evBoxOk 8 ⟨1487, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      343 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      9 1 (m7bbhb_02b_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_59 <|
  hr
private theorem m7bbhb_02b_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      511 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      343 32 (m7bbhb_02b_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_119 <|
  hr
private theorem m7bbhb_02b_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      1391 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      511 32 (m7bbhb_02b_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_179 <|
  hr
private theorem m7bbhb_02b_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      1391 32 m7bbhb_02b_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev8_183 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbhb_02b_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      8 48 1
      9 1 m7bbhb_02b_ev8_boxes = true :=
  m7bbhb_02b_ev8_ok_s0 <|
  m7bbhb_02b_ev8_ok_s1 <|
  m7bbhb_02b_ev8_ok_s2 <|
  m7bbhb_02b_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
