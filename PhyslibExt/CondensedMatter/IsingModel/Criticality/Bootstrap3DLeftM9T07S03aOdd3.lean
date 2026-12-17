/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03aCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07s_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03a_od3_0 :
    m9t07s_03a_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_1 :
    m9t07s_03a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_2 :
    m9t07s_03a_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_3 :
    m9t07s_03a_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_4 :
    m9t07s_03a_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_5 :
    m9t07s_03a_odBoxOk 3
      ⟨68, 69, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_6 :
    m9t07s_03a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_7 :
    m9t07s_03a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_8 :
    m9t07s_03a_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_9 :
    m9t07s_03a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_10 :
    m9t07s_03a_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_11 :
    m9t07s_03a_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_12 :
    m9t07s_03a_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_13 :
    m9t07s_03a_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_14 :
    m9t07s_03a_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_15 :
    m9t07s_03a_odBoxOk 3
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_16 :
    m9t07s_03a_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_17 :
    m9t07s_03a_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_18 :
    m9t07s_03a_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_19 :
    m9t07s_03a_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_20 :
    m9t07s_03a_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_21 :
    m9t07s_03a_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_22 :
    m9t07s_03a_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_23 :
    m9t07s_03a_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_24 :
    m9t07s_03a_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_25 :
    m9t07s_03a_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_26 :
    m9t07s_03a_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_27 :
    m9t07s_03a_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_28 :
    m9t07s_03a_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_29 :
    m9t07s_03a_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_30 :
    m9t07s_03a_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_31 :
    m9t07s_03a_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_32 :
    m9t07s_03a_odBoxOk 3
      ⟨300, 301, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_33 :
    m9t07s_03a_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_34 :
    m9t07s_03a_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_35 :
    m9t07s_03a_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_36 :
    m9t07s_03a_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_37 :
    m9t07s_03a_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_38 :
    m9t07s_03a_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_39 :
    m9t07s_03a_odBoxOk 3
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_40 :
    m9t07s_03a_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_41 :
    m9t07s_03a_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_42 :
    m9t07s_03a_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_43 :
    m9t07s_03a_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_44 :
    m9t07s_03a_odBoxOk 3
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_45 :
    m9t07s_03a_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_46 :
    m9t07s_03a_odBoxOk 3
      ⟨321, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_47 :
    m9t07s_03a_odBoxOk 3
      ⟨325, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_48 :
    m9t07s_03a_odBoxOk 3
      ⟨329, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_49 :
    m9t07s_03a_odBoxOk 3
      ⟨333, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_50 :
    m9t07s_03a_odBoxOk 3
      ⟨337, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_51 :
    m9t07s_03a_odBoxOk 3
      ⟨341, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_52 :
    m9t07s_03a_odBoxOk 3
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_53 :
    m9t07s_03a_odBoxOk 3
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_54 :
    m9t07s_03a_odBoxOk 3
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_55 :
    m9t07s_03a_odBoxOk 3
      ⟨357, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_56 :
    m9t07s_03a_odBoxOk 3
      ⟨365, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_57 :
    m9t07s_03a_odBoxOk 3
      ⟨373, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_58 :
    m9t07s_03a_odBoxOk 3
      ⟨381, 389, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_59 :
    m9t07s_03a_odBoxOk 3
      ⟨389, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_60 :
    m9t07s_03a_odBoxOk 3
      ⟨397, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_61 :
    m9t07s_03a_odBoxOk 3
      ⟨405, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_62 :
    m9t07s_03a_odBoxOk 3
      ⟨413, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_63 :
    m9t07s_03a_odBoxOk 3
      ⟨421, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_64 :
    m9t07s_03a_odBoxOk 3
      ⟨429, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_65 :
    m9t07s_03a_odBoxOk 3
      ⟨437, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_66 :
    m9t07s_03a_odBoxOk 3
      ⟨445, 453, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_67 :
    m9t07s_03a_odBoxOk 3
      ⟨453, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_68 :
    m9t07s_03a_odBoxOk 3
      ⟨461, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_69 :
    m9t07s_03a_odBoxOk 3
      ⟨469, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_70 :
    m9t07s_03a_odBoxOk 3
      ⟨477, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_71 :
    m9t07s_03a_odBoxOk 3
      ⟨485, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_72 :
    m9t07s_03a_odBoxOk 3
      ⟨493, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_73 :
    m9t07s_03a_odBoxOk 3
      ⟨501, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_74 :
    m9t07s_03a_odBoxOk 3
      ⟨509, 517, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_75 :
    m9t07s_03a_odBoxOk 3
      ⟨517, 525, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_76 :
    m9t07s_03a_odBoxOk 3
      ⟨525, 533, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_77 :
    m9t07s_03a_odBoxOk 3
      ⟨533, 541, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_78 :
    m9t07s_03a_odBoxOk 3
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_79 :
    m9t07s_03a_odBoxOk 3
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_80 :
    m9t07s_03a_odBoxOk 3
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_81 :
    m9t07s_03a_odBoxOk 3
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_82 :
    m9t07s_03a_odBoxOk 3
      ⟨557, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_83 :
    m9t07s_03a_odBoxOk 3
      ⟨561, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_84 :
    m9t07s_03a_odBoxOk 3
      ⟨565, 569, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_85 :
    m9t07s_03a_odBoxOk 3
      ⟨569, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_86 :
    m9t07s_03a_odBoxOk 3
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_87 :
    m9t07s_03a_odBoxOk 3
      ⟨577, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_88 :
    m9t07s_03a_odBoxOk 3
      ⟨581, 585, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_89 :
    m9t07s_03a_odBoxOk 3
      ⟨585, 589, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_90 :
    m9t07s_03a_odBoxOk 3
      ⟨589, 593, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_91 :
    m9t07s_03a_odBoxOk 3
      ⟨593, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_92 :
    m9t07s_03a_odBoxOk 3
      ⟨595, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_93 :
    m9t07s_03a_odBoxOk 3
      ⟨597, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_94 :
    m9t07s_03a_odBoxOk 3
      ⟨599, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_95 :
    m9t07s_03a_odBoxOk 3
      ⟨601, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_96 :
    m9t07s_03a_odBoxOk 3
      ⟨603, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_97 :
    m9t07s_03a_odBoxOk 3
      ⟨605, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_98 :
    m9t07s_03a_odBoxOk 3
      ⟨607, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_99 :
    m9t07s_03a_odBoxOk 3
      ⟨609, 613, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_100 :
    m9t07s_03a_odBoxOk 3
      ⟨613, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_101 :
    m9t07s_03a_odBoxOk 3
      ⟨617, 621, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_102 :
    m9t07s_03a_odBoxOk 3
      ⟨621, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_103 :
    m9t07s_03a_odBoxOk 3
      ⟨625, 629, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_104 :
    m9t07s_03a_odBoxOk 3
      ⟨629, 633, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_105 :
    m9t07s_03a_odBoxOk 3
      ⟨633, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_106 :
    m9t07s_03a_odBoxOk 3
      ⟨637, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_107 :
    m9t07s_03a_odBoxOk 3
      ⟨641, 645, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_108 :
    m9t07s_03a_odBoxOk 3
      ⟨645, 649, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_109 :
    m9t07s_03a_odBoxOk 3
      ⟨649, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_110 :
    m9t07s_03a_odBoxOk 3
      ⟨657, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_111 :
    m9t07s_03a_odBoxOk 3
      ⟨665, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_112 :
    m9t07s_03a_odBoxOk 3
      ⟨673, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_113 :
    m9t07s_03a_odBoxOk 3
      ⟨681, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_114 :
    m9t07s_03a_odBoxOk 3
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_115 :
    m9t07s_03a_odBoxOk 3
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_116 :
    m9t07s_03a_odBoxOk 3
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_117 :
    m9t07s_03a_odBoxOk 3
      ⟨713, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_118 :
    m9t07s_03a_odBoxOk 3
      ⟨721, 729, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_119 :
    m9t07s_03a_odBoxOk 3
      ⟨729, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_120 :
    m9t07s_03a_odBoxOk 3
      ⟨745, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_121 :
    m9t07s_03a_odBoxOk 3
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_122 :
    m9t07s_03a_odBoxOk 3
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_123 :
    m9t07s_03a_odBoxOk 3
      ⟨793, 809, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_124 :
    m9t07s_03a_odBoxOk 3
      ⟨809, 825, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_125 :
    m9t07s_03a_odBoxOk 3
      ⟨825, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_126 :
    m9t07s_03a_odBoxOk 3
      ⟨841, 857, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_127 :
    m9t07s_03a_odBoxOk 3
      ⟨857, 873, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_128 :
    m9t07s_03a_odBoxOk 3
      ⟨873, 889, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_129 :
    m9t07s_03a_odBoxOk 3
      ⟨889, 905, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_130 :
    m9t07s_03a_odBoxOk 3
      ⟨905, 937, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_131 :
    m9t07s_03a_odBoxOk 3
      ⟨937, 969, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_132 :
    m9t07s_03a_odBoxOk 3
      ⟨969, 1001, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_133 :
    m9t07s_03a_odBoxOk 3
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_134 :
    m9t07s_03a_odBoxOk 3
      ⟨1033, 1065, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_135 :
    m9t07s_03a_odBoxOk 3
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_136 :
    m9t07s_03a_odBoxOk 3
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_137 :
    m9t07s_03a_odBoxOk 3
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_138 :
    m9t07s_03a_odBoxOk 3
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_139 :
    m9t07s_03a_odBoxOk 3
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_140 :
    m9t07s_03a_odBoxOk 3
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_141 :
    m9t07s_03a_odBoxOk 3
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_142 :
    m9t07s_03a_odBoxOk 3
      ⟨1289, 1353, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_143 :
    m9t07s_03a_odBoxOk 3
      ⟨1353, 1417, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_144 :
    m9t07s_03a_odBoxOk 3
      ⟨1417, 1481, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_145 :
    m9t07s_03a_odBoxOk 3
      ⟨1481, 1545, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_146 :
    m9t07s_03a_odBoxOk 3
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_147 :
    m9t07s_03a_odBoxOk 3
      ⟨1609, 1673, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_148 :
    m9t07s_03a_odBoxOk 3
      ⟨1673, 1737, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_149 :
    m9t07s_03a_odBoxOk 3
      ⟨1737, 1801, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_150 :
    m9t07s_03a_odBoxOk 3
      ⟨1801, 1865, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_151 :
    m9t07s_03a_odBoxOk 3
      ⟨1865, 1929, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_152 :
    m9t07s_03a_odBoxOk 3
      ⟨1929, 1993, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_153 :
    m9t07s_03a_odBoxOk 3
      ⟨1993, 2057, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_154 :
    m9t07s_03a_odBoxOk 3
      ⟨2057, 2185, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_155 :
    m9t07s_03a_odBoxOk 3
      ⟨2185, 2313, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_156 :
    m9t07s_03a_odBoxOk 3
      ⟨2313, 2441, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_157 :
    m9t07s_03a_odBoxOk 3
      ⟨2441, 2569, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_158 :
    m9t07s_03a_odBoxOk 3
      ⟨2569, 2697, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_159 :
    m9t07s_03a_odBoxOk 3
      ⟨2697, 2825, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_160 :
    m9t07s_03a_odBoxOk 3
      ⟨5650, 5897, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_161 :
    m9t07s_03a_odBoxOk 3
      ⟨5897, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      397 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      4 1 (m9t07s_03a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_59 <|
  hr
private theorem m9t07s_03a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      745 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      397 64 (m9t07s_03a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_119 <|
  hr
private theorem m9t07s_03a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      745 64 m9t07s_03a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03a_od3_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03a_pPos m9t07s_03a_pNeg m9t07s_03a_pPosCol m9t07s_03a_pNegCol
      2066 2067 5591 5592 4000 3
      48 1
      4 1 m9t07s_03a_od3_boxes = true :=
  m9t07s_03a_od3_ok_s0 <|
  m9t07s_03a_od3_ok_s1 <|
  m9t07s_03a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
