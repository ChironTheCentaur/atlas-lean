/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 4 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev8_0 :
    hr2l_00_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_1 :
    hr2l_00_evBoxOk 8 ⟨577, 579, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_2 :
    hr2l_00_evBoxOk 8 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_3 :
    hr2l_00_evBoxOk 8 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_4 :
    hr2l_00_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_5 :
    hr2l_00_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_6 :
    hr2l_00_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_7 :
    hr2l_00_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_8 :
    hr2l_00_evBoxOk 8 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_9 :
    hr2l_00_evBoxOk 8 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_10 :
    hr2l_00_evBoxOk 8 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_11 :
    hr2l_00_evBoxOk 8 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_12 :
    hr2l_00_evBoxOk 8 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_13 :
    hr2l_00_evBoxOk 8 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_14 :
    hr2l_00_evBoxOk 8 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_15 :
    hr2l_00_evBoxOk 8 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_16 :
    hr2l_00_evBoxOk 8 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_17 :
    hr2l_00_evBoxOk 8 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_18 :
    hr2l_00_evBoxOk 8 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_19 :
    hr2l_00_evBoxOk 8 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_20 :
    hr2l_00_evBoxOk 8 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_21 :
    hr2l_00_evBoxOk 8 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_22 :
    hr2l_00_evBoxOk 8 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_23 :
    hr2l_00_evBoxOk 8 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_24 :
    hr2l_00_evBoxOk 8 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_25 :
    hr2l_00_evBoxOk 8 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_26 :
    hr2l_00_evBoxOk 8 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_27 :
    hr2l_00_evBoxOk 8 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_28 :
    hr2l_00_evBoxOk 8 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_29 :
    hr2l_00_evBoxOk 8 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_30 :
    hr2l_00_evBoxOk 8 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_31 :
    hr2l_00_evBoxOk 8 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_32 :
    hr2l_00_evBoxOk 8 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_33 :
    hr2l_00_evBoxOk 8 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_34 :
    hr2l_00_evBoxOk 8 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_35 :
    hr2l_00_evBoxOk 8 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_36 :
    hr2l_00_evBoxOk 8 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_37 :
    hr2l_00_evBoxOk 8 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_38 :
    hr2l_00_evBoxOk 8 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_39 :
    hr2l_00_evBoxOk 8 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_40 :
    hr2l_00_evBoxOk 8 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_41 :
    hr2l_00_evBoxOk 8 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_42 :
    hr2l_00_evBoxOk 8 ⟨659, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_43 :
    hr2l_00_evBoxOk 8 ⟨661, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_44 :
    hr2l_00_evBoxOk 8 ⟨663, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_45 :
    hr2l_00_evBoxOk 8 ⟨665, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_46 :
    hr2l_00_evBoxOk 8 ⟨667, 669, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_47 :
    hr2l_00_evBoxOk 8 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_48 :
    hr2l_00_evBoxOk 8 ⟨335, 336, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_49 :
    hr2l_00_evBoxOk 8 ⟨336, 337, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_50 :
    hr2l_00_evBoxOk 8 ⟨337, 338, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_51 :
    hr2l_00_evBoxOk 8 ⟨338, 339, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_52 :
    hr2l_00_evBoxOk 8 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_53 :
    hr2l_00_evBoxOk 8 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_54 :
    hr2l_00_evBoxOk 8 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_55 :
    hr2l_00_evBoxOk 8 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_56 :
    hr2l_00_evBoxOk 8 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_57 :
    hr2l_00_evBoxOk 8 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_58 :
    hr2l_00_evBoxOk 8 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_59 :
    hr2l_00_evBoxOk 8 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_60 :
    hr2l_00_evBoxOk 8 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_61 :
    hr2l_00_evBoxOk 8 ⟨348, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_62 :
    hr2l_00_evBoxOk 8 ⟨349, 350, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_63 :
    hr2l_00_evBoxOk 8 ⟨350, 351, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_64 :
    hr2l_00_evBoxOk 8 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_65 :
    hr2l_00_evBoxOk 8 ⟨176, 177, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_66 :
    hr2l_00_evBoxOk 8 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_67 :
    hr2l_00_evBoxOk 8 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_68 :
    hr2l_00_evBoxOk 8 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_69 :
    hr2l_00_evBoxOk 8 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_70 :
    hr2l_00_evBoxOk 8 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_71 :
    hr2l_00_evBoxOk 8 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_72 :
    hr2l_00_evBoxOk 8 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_73 :
    hr2l_00_evBoxOk 8 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_74 :
    hr2l_00_evBoxOk 8 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_75 :
    hr2l_00_evBoxOk 8 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_76 :
    hr2l_00_evBoxOk 8 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_77 :
    hr2l_00_evBoxOk 8 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_78 :
    hr2l_00_evBoxOk 8 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_79 :
    hr2l_00_evBoxOk 8 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_80 :
    hr2l_00_evBoxOk 8 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_81 :
    hr2l_00_evBoxOk 8 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_82 :
    hr2l_00_evBoxOk 8 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_83 :
    hr2l_00_evBoxOk 8 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_84 :
    hr2l_00_evBoxOk 8 ⟨195, 197, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_85 :
    hr2l_00_evBoxOk 8 ⟨197, 199, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_86 :
    hr2l_00_evBoxOk 8 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_87 :
    hr2l_00_evBoxOk 8 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_88 :
    hr2l_00_evBoxOk 8 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_89 :
    hr2l_00_evBoxOk 8 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_90 :
    hr2l_00_evBoxOk 8 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_91 :
    hr2l_00_evBoxOk 8 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_92 :
    hr2l_00_evBoxOk 8 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_93 :
    hr2l_00_evBoxOk 8 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_94 :
    hr2l_00_evBoxOk 8 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_95 :
    hr2l_00_evBoxOk 8 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_96 :
    hr2l_00_evBoxOk 8 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_97 :
    hr2l_00_evBoxOk 8 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_98 :
    hr2l_00_evBoxOk 8 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_99 :
    hr2l_00_evBoxOk 8 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_100 :
    hr2l_00_evBoxOk 8 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_101 :
    hr2l_00_evBoxOk 8 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_102 :
    hr2l_00_evBoxOk 8 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_103 :
    hr2l_00_evBoxOk 8 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_104 :
    hr2l_00_evBoxOk 8 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_105 :
    hr2l_00_evBoxOk 8 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_106 :
    hr2l_00_evBoxOk 8 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_107 :
    hr2l_00_evBoxOk 8 ⟨241, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_108 :
    hr2l_00_evBoxOk 8 ⟨243, 245, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_109 :
    hr2l_00_evBoxOk 8 ⟨245, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_110 :
    hr2l_00_evBoxOk 8 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_111 :
    hr2l_00_evBoxOk 8 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_112 :
    hr2l_00_evBoxOk 8 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_113 :
    hr2l_00_evBoxOk 8 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_114 :
    hr2l_00_evBoxOk 8 ⟨255, 259, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_115 :
    hr2l_00_evBoxOk 8 ⟨259, 263, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_116 :
    hr2l_00_evBoxOk 8 ⟨263, 267, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_117 :
    hr2l_00_evBoxOk 8 ⟨267, 271, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_118 :
    hr2l_00_evBoxOk 8 ⟨271, 275, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_119 :
    hr2l_00_evBoxOk 8 ⟨275, 279, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_120 :
    hr2l_00_evBoxOk 8 ⟨279, 283, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_121 :
    hr2l_00_evBoxOk 8 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_122 :
    hr2l_00_evBoxOk 8 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_123 :
    hr2l_00_evBoxOk 8 ⟨291, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_124 :
    hr2l_00_evBoxOk 8 ⟨295, 299, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_125 :
    hr2l_00_evBoxOk 8 ⟨299, 303, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_126 :
    hr2l_00_evBoxOk 8 ⟨303, 307, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_127 :
    hr2l_00_evBoxOk 8 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_128 :
    hr2l_00_evBoxOk 8 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_129 :
    hr2l_00_evBoxOk 8 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_130 :
    hr2l_00_evBoxOk 8 ⟨319, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_131 :
    hr2l_00_evBoxOk 8 ⟨323, 327, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_132 :
    hr2l_00_evBoxOk 8 ⟨327, 335, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_133 :
    hr2l_00_evBoxOk 8 ⟨335, 343, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_134 :
    hr2l_00_evBoxOk 8 ⟨343, 351, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_135 :
    hr2l_00_evBoxOk 8 ⟨351, 359, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_136 :
    hr2l_00_evBoxOk 8 ⟨359, 367, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_137 :
    hr2l_00_evBoxOk 8 ⟨367, 375, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_138 :
    hr2l_00_evBoxOk 8 ⟨375, 383, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_139 :
    hr2l_00_evBoxOk 8 ⟨383, 391, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_140 :
    hr2l_00_evBoxOk 8 ⟨391, 399, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_141 :
    hr2l_00_evBoxOk 8 ⟨399, 407, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_142 :
    hr2l_00_evBoxOk 8 ⟨407, 415, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_143 :
    hr2l_00_evBoxOk 8 ⟨415, 423, 16, 12, 5, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_144 :
    hr2l_00_evBoxOk 8 ⟨423, 431, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_145 :
    hr2l_00_evBoxOk 8 ⟨431, 439, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_146 :
    hr2l_00_evBoxOk 8 ⟨439, 447, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_147 :
    hr2l_00_evBoxOk 8 ⟨447, 455, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_148 :
    hr2l_00_evBoxOk 8 ⟨455, 471, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_149 :
    hr2l_00_evBoxOk 8 ⟨471, 487, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_150 :
    hr2l_00_evBoxOk 8 ⟨487, 503, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_151 :
    hr2l_00_evBoxOk 8 ⟨503, 519, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_152 :
    hr2l_00_evBoxOk 8 ⟨519, 535, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_153 :
    hr2l_00_evBoxOk 8 ⟨535, 551, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_154 :
    hr2l_00_evBoxOk 8 ⟨551, 567, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_155 :
    hr2l_00_evBoxOk 8 ⟨567, 583, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_156 :
    hr2l_00_evBoxOk 8 ⟨583, 599, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_157 :
    hr2l_00_evBoxOk 8 ⟨599, 615, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_158 :
    hr2l_00_evBoxOk 8 ⟨615, 631, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_159 :
    hr2l_00_evBoxOk 8 ⟨631, 647, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_160 :
    hr2l_00_evBoxOk 8 ⟨647, 663, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_161 :
    hr2l_00_evBoxOk 8 ⟨663, 679, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_162 :
    hr2l_00_evBoxOk 8 ⟨679, 695, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_163 :
    hr2l_00_evBoxOk 8 ⟨695, 711, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_164 :
    hr2l_00_evBoxOk 8 ⟨711, 727, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_165 :
    hr2l_00_evBoxOk 8 ⟨727, 759, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_166 :
    hr2l_00_evBoxOk 8 ⟨759, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      347 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      9 1 (hr2l_00_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_59 <|
  hr
private theorem hr2l_00_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      279 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      347 32 (hr2l_00_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_119 <|
  hr
private theorem hr2l_00_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      279 16 hr2l_00_ev8_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev8_166 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem hr2l_00_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      8 48 1
      9 1 hr2l_00_ev8_boxes = true :=
  hr2l_00_ev8_ok_s0 <|
  hr2l_00_ev8_ok_s1 <|
  hr2l_00_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
