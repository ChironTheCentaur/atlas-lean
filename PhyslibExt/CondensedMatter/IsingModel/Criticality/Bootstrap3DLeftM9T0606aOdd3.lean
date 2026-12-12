/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0606aCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_06a_od3_0 :
    m9t06_06a_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_1 :
    m9t06_06a_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_2 :
    m9t06_06a_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_3 :
    m9t06_06a_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_4 :
    m9t06_06a_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_5 :
    m9t06_06a_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_6 :
    m9t06_06a_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_7 :
    m9t06_06a_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_8 :
    m9t06_06a_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_9 :
    m9t06_06a_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_10 :
    m9t06_06a_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_11 :
    m9t06_06a_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_12 :
    m9t06_06a_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_13 :
    m9t06_06a_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_14 :
    m9t06_06a_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_15 :
    m9t06_06a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_16 :
    m9t06_06a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_17 :
    m9t06_06a_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_18 :
    m9t06_06a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_19 :
    m9t06_06a_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_20 :
    m9t06_06a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_21 :
    m9t06_06a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_22 :
    m9t06_06a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_23 :
    m9t06_06a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_24 :
    m9t06_06a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_25 :
    m9t06_06a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_26 :
    m9t06_06a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_27 :
    m9t06_06a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_28 :
    m9t06_06a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_29 :
    m9t06_06a_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_30 :
    m9t06_06a_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_31 :
    m9t06_06a_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_32 :
    m9t06_06a_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_33 :
    m9t06_06a_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_34 :
    m9t06_06a_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_35 :
    m9t06_06a_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_36 :
    m9t06_06a_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_37 :
    m9t06_06a_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_38 :
    m9t06_06a_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_39 :
    m9t06_06a_odBoxOk 3
      ⟨596, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_40 :
    m9t06_06a_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_41 :
    m9t06_06a_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_42 :
    m9t06_06a_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_43 :
    m9t06_06a_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_44 :
    m9t06_06a_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_45 :
    m9t06_06a_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_46 :
    m9t06_06a_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_47 :
    m9t06_06a_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_48 :
    m9t06_06a_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_49 :
    m9t06_06a_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_50 :
    m9t06_06a_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_51 :
    m9t06_06a_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_52 :
    m9t06_06a_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_53 :
    m9t06_06a_odBoxOk 3
      ⟨305, 306, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_54 :
    m9t06_06a_odBoxOk 3
      ⟨306, 307, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_55 :
    m9t06_06a_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_56 :
    m9t06_06a_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_57 :
    m9t06_06a_odBoxOk 3
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_58 :
    m9t06_06a_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_59 :
    m9t06_06a_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_60 :
    m9t06_06a_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_61 :
    m9t06_06a_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_62 :
    m9t06_06a_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_63 :
    m9t06_06a_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_64 :
    m9t06_06a_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_65 :
    m9t06_06a_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_66 :
    m9t06_06a_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_67 :
    m9t06_06a_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_68 :
    m9t06_06a_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_69 :
    m9t06_06a_odBoxOk 3
      ⟨321, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_70 :
    m9t06_06a_odBoxOk 3
      ⟨323, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_71 :
    m9t06_06a_odBoxOk 3
      ⟨325, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_72 :
    m9t06_06a_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_73 :
    m9t06_06a_odBoxOk 3
      ⟨329, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_74 :
    m9t06_06a_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_75 :
    m9t06_06a_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_76 :
    m9t06_06a_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_77 :
    m9t06_06a_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_78 :
    m9t06_06a_odBoxOk 3
      ⟨339, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_79 :
    m9t06_06a_odBoxOk 3
      ⟨341, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_80 :
    m9t06_06a_odBoxOk 3
      ⟨343, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_81 :
    m9t06_06a_odBoxOk 3
      ⟨345, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_82 :
    m9t06_06a_odBoxOk 3
      ⟨347, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_83 :
    m9t06_06a_odBoxOk 3
      ⟨349, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_84 :
    m9t06_06a_odBoxOk 3
      ⟨351, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_85 :
    m9t06_06a_odBoxOk 3
      ⟨353, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_86 :
    m9t06_06a_odBoxOk 3
      ⟨355, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_87 :
    m9t06_06a_odBoxOk 3
      ⟨357, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_88 :
    m9t06_06a_odBoxOk 3
      ⟨359, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_89 :
    m9t06_06a_odBoxOk 3
      ⟨361, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_90 :
    m9t06_06a_odBoxOk 3
      ⟨363, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_91 :
    m9t06_06a_odBoxOk 3
      ⟨365, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_92 :
    m9t06_06a_odBoxOk 3
      ⟨367, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_93 :
    m9t06_06a_odBoxOk 3
      ⟨369, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_94 :
    m9t06_06a_odBoxOk 3
      ⟨371, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_95 :
    m9t06_06a_odBoxOk 3
      ⟨373, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_96 :
    m9t06_06a_odBoxOk 3
      ⟨375, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_97 :
    m9t06_06a_odBoxOk 3
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_98 :
    m9t06_06a_odBoxOk 3
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_99 :
    m9t06_06a_odBoxOk 3
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_100 :
    m9t06_06a_odBoxOk 3
      ⟨383, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_101 :
    m9t06_06a_odBoxOk 3
      ⟨385, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_102 :
    m9t06_06a_odBoxOk 3
      ⟨387, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_103 :
    m9t06_06a_odBoxOk 3
      ⟨389, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_104 :
    m9t06_06a_odBoxOk 3
      ⟨391, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_105 :
    m9t06_06a_odBoxOk 3
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_106 :
    m9t06_06a_odBoxOk 3
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_107 :
    m9t06_06a_odBoxOk 3
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_108 :
    m9t06_06a_odBoxOk 3
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_109 :
    m9t06_06a_odBoxOk 3
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_110 :
    m9t06_06a_odBoxOk 3
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_111 :
    m9t06_06a_odBoxOk 3
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_112 :
    m9t06_06a_odBoxOk 3
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_113 :
    m9t06_06a_odBoxOk 3
      ⟨409, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_114 :
    m9t06_06a_odBoxOk 3
      ⟨411, 413, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_115 :
    m9t06_06a_odBoxOk 3
      ⟨413, 415, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_116 :
    m9t06_06a_odBoxOk 3
      ⟨415, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_117 :
    m9t06_06a_odBoxOk 3
      ⟨417, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_118 :
    m9t06_06a_odBoxOk 3
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_119 :
    m9t06_06a_odBoxOk 3
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_120 :
    m9t06_06a_odBoxOk 3
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_121 :
    m9t06_06a_odBoxOk 3
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_122 :
    m9t06_06a_odBoxOk 3
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_123 :
    m9t06_06a_odBoxOk 3
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_124 :
    m9t06_06a_odBoxOk 3
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_125 :
    m9t06_06a_odBoxOk 3
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_126 :
    m9t06_06a_odBoxOk 3
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_127 :
    m9t06_06a_odBoxOk 3
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_128 :
    m9t06_06a_odBoxOk 3
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_129 :
    m9t06_06a_odBoxOk 3
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_130 :
    m9t06_06a_odBoxOk 3
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_131 :
    m9t06_06a_odBoxOk 3
      ⟨445, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_132 :
    m9t06_06a_odBoxOk 3
      ⟨447, 449, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_133 :
    m9t06_06a_odBoxOk 3
      ⟨449, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_134 :
    m9t06_06a_odBoxOk 3
      ⟨451, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_135 :
    m9t06_06a_odBoxOk 3
      ⟨453, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_136 :
    m9t06_06a_odBoxOk 3
      ⟨455, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_137 :
    m9t06_06a_odBoxOk 3
      ⟨457, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_138 :
    m9t06_06a_odBoxOk 3
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_139 :
    m9t06_06a_odBoxOk 3
      ⟨461, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_140 :
    m9t06_06a_odBoxOk 3
      ⟨463, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_141 :
    m9t06_06a_odBoxOk 3
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_142 :
    m9t06_06a_odBoxOk 3
      ⟨467, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_143 :
    m9t06_06a_odBoxOk 3
      ⟨469, 471, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_144 :
    m9t06_06a_odBoxOk 3
      ⟨471, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_145 :
    m9t06_06a_odBoxOk 3
      ⟨473, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_146 :
    m9t06_06a_odBoxOk 3
      ⟨475, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_147 :
    m9t06_06a_odBoxOk 3
      ⟨477, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_148 :
    m9t06_06a_odBoxOk 3
      ⟨479, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_149 :
    m9t06_06a_odBoxOk 3
      ⟨481, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_150 :
    m9t06_06a_odBoxOk 3
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_151 :
    m9t06_06a_odBoxOk 3
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_152 :
    m9t06_06a_odBoxOk 3
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_153 :
    m9t06_06a_odBoxOk 3
      ⟨489, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_154 :
    m9t06_06a_odBoxOk 3
      ⟨491, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_155 :
    m9t06_06a_odBoxOk 3
      ⟨493, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_156 :
    m9t06_06a_odBoxOk 3
      ⟨495, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_157 :
    m9t06_06a_odBoxOk 3
      ⟨497, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_158 :
    m9t06_06a_odBoxOk 3
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_159 :
    m9t06_06a_odBoxOk 3
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_160 :
    m9t06_06a_odBoxOk 3
      ⟨503, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_161 :
    m9t06_06a_odBoxOk 3
      ⟨505, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_162 :
    m9t06_06a_odBoxOk 3
      ⟨507, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_163 :
    m9t06_06a_odBoxOk 3
      ⟨509, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_164 :
    m9t06_06a_odBoxOk 3
      ⟨511, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_165 :
    m9t06_06a_odBoxOk 3
      ⟨513, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_166 :
    m9t06_06a_odBoxOk 3
      ⟨515, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_167 :
    m9t06_06a_odBoxOk 3
      ⟨517, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_168 :
    m9t06_06a_odBoxOk 3
      ⟨519, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_169 :
    m9t06_06a_odBoxOk 3
      ⟨521, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_170 :
    m9t06_06a_odBoxOk 3
      ⟨523, 525, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_171 :
    m9t06_06a_odBoxOk 3
      ⟨525, 527, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_172 :
    m9t06_06a_odBoxOk 3
      ⟨527, 529, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_173 :
    m9t06_06a_odBoxOk 3
      ⟨529, 531, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_174 :
    m9t06_06a_odBoxOk 3
      ⟨531, 533, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_175 :
    m9t06_06a_odBoxOk 3
      ⟨533, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_176 :
    m9t06_06a_odBoxOk 3
      ⟨535, 537, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_177 :
    m9t06_06a_odBoxOk 3
      ⟨537, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_178 :
    m9t06_06a_odBoxOk 3
      ⟨539, 541, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_179 :
    m9t06_06a_odBoxOk 3
      ⟨541, 543, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_180 :
    m9t06_06a_odBoxOk 3
      ⟨543, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_181 :
    m9t06_06a_odBoxOk 3
      ⟨545, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_182 :
    m9t06_06a_odBoxOk 3
      ⟨547, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_183 :
    m9t06_06a_odBoxOk 3
      ⟨549, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_184 :
    m9t06_06a_odBoxOk 3
      ⟨551, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_185 :
    m9t06_06a_odBoxOk 3
      ⟨553, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_186 :
    m9t06_06a_odBoxOk 3
      ⟨555, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_187 :
    m9t06_06a_odBoxOk 3
      ⟨557, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_188 :
    m9t06_06a_odBoxOk 3
      ⟨559, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_189 :
    m9t06_06a_odBoxOk 3
      ⟨561, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_190 :
    m9t06_06a_odBoxOk 3
      ⟨563, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_191 :
    m9t06_06a_odBoxOk 3
      ⟨565, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_192 :
    m9t06_06a_odBoxOk 3
      ⟨567, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_193 :
    m9t06_06a_odBoxOk 3
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_194 :
    m9t06_06a_odBoxOk 3
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_195 :
    m9t06_06a_odBoxOk 3
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_196 :
    m9t06_06a_odBoxOk 3
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_197 :
    m9t06_06a_odBoxOk 3
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_198 :
    m9t06_06a_odBoxOk 3
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_199 :
    m9t06_06a_odBoxOk 3
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_200 :
    m9t06_06a_odBoxOk 3
      ⟨583, 587, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_201 :
    m9t06_06a_odBoxOk 3
      ⟨587, 591, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_202 :
    m9t06_06a_odBoxOk 3
      ⟨591, 595, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_203 :
    m9t06_06a_odBoxOk 3
      ⟨595, 599, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_204 :
    m9t06_06a_odBoxOk 3
      ⟨599, 603, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_205 :
    m9t06_06a_odBoxOk 3
      ⟨603, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_206 :
    m9t06_06a_odBoxOk 3
      ⟨607, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_207 :
    m9t06_06a_odBoxOk 3
      ⟨611, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_208 :
    m9t06_06a_odBoxOk 3
      ⟨615, 619, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_209 :
    m9t06_06a_odBoxOk 3
      ⟨619, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_210 :
    m9t06_06a_odBoxOk 3
      ⟨623, 627, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_211 :
    m9t06_06a_odBoxOk 3
      ⟨627, 631, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_212 :
    m9t06_06a_odBoxOk 3
      ⟨631, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_213 :
    m9t06_06a_odBoxOk 3
      ⟨635, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_214 :
    m9t06_06a_odBoxOk 3
      ⟨639, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_215 :
    m9t06_06a_odBoxOk 3
      ⟨643, 647, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_216 :
    m9t06_06a_odBoxOk 3
      ⟨647, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_217 :
    m9t06_06a_odBoxOk 3
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_218 :
    m9t06_06a_odBoxOk 3
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_219 :
    m9t06_06a_odBoxOk 3
      ⟨659, 667, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_220 :
    m9t06_06a_odBoxOk 3
      ⟨667, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_221 :
    m9t06_06a_odBoxOk 3
      ⟨675, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_222 :
    m9t06_06a_odBoxOk 3
      ⟨683, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_223 :
    m9t06_06a_odBoxOk 3
      ⟨691, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_224 :
    m9t06_06a_odBoxOk 3
      ⟨699, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_225 :
    m9t06_06a_odBoxOk 3
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_226 :
    m9t06_06a_odBoxOk 3
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_227 :
    m9t06_06a_odBoxOk 3
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_228 :
    m9t06_06a_odBoxOk 3
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_229 :
    m9t06_06a_odBoxOk 3
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_230 :
    m9t06_06a_odBoxOk 3
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_231 :
    m9t06_06a_odBoxOk 3
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_232 :
    m9t06_06a_odBoxOk 3
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_233 :
    m9t06_06a_odBoxOk 3
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_234 :
    m9t06_06a_odBoxOk 3
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_235 :
    m9t06_06a_odBoxOk 3
      ⟨787, 803, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_236 :
    m9t06_06a_odBoxOk 3
      ⟨803, 819, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_237 :
    m9t06_06a_odBoxOk 3
      ⟨819, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_238 :
    m9t06_06a_odBoxOk 3
      ⟨835, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_239 :
    m9t06_06a_odBoxOk 3
      ⟨851, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_240 :
    m9t06_06a_odBoxOk 3
      ⟨867, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_241 :
    m9t06_06a_odBoxOk 3
      ⟨883, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_242 :
    m9t06_06a_odBoxOk 3
      ⟨899, 915, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_243 :
    m9t06_06a_odBoxOk 3
      ⟨915, 931, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_244 :
    m9t06_06a_odBoxOk 3
      ⟨931, 947, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_245 :
    m9t06_06a_odBoxOk 3
      ⟨947, 963, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_246 :
    m9t06_06a_odBoxOk 3
      ⟨963, 979, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_247 :
    m9t06_06a_odBoxOk 3
      ⟨979, 995, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_248 :
    m9t06_06a_odBoxOk 3
      ⟨995, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_249 :
    m9t06_06a_odBoxOk 3
      ⟨1011, 1043, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_250 :
    m9t06_06a_odBoxOk 3
      ⟨1043, 1075, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_251 :
    m9t06_06a_odBoxOk 3
      ⟨1075, 1107, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_252 :
    m9t06_06a_odBoxOk 3
      ⟨1107, 1139, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_253 :
    m9t06_06a_odBoxOk 3
      ⟨1139, 1171, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_254 :
    m9t06_06a_odBoxOk 3
      ⟨1171, 1203, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_255 :
    m9t06_06a_odBoxOk 3
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_256 :
    m9t06_06a_odBoxOk 3
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_257 :
    m9t06_06a_odBoxOk 3
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_258 :
    m9t06_06a_odBoxOk 3
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_259 :
    m9t06_06a_odBoxOk 3
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_260 :
    m9t06_06a_odBoxOk 3
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_261 :
    m9t06_06a_odBoxOk 3
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_262 :
    m9t06_06a_odBoxOk 3
      ⟨1427, 1459, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_263 :
    m9t06_06a_odBoxOk 3
      ⟨1459, 1523, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_264 :
    m9t06_06a_odBoxOk 3
      ⟨1523, 1587, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_265 :
    m9t06_06a_odBoxOk 3
      ⟨1587, 1651, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_266 :
    m9t06_06a_odBoxOk 3
      ⟨1651, 1715, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_267 :
    m9t06_06a_odBoxOk 3
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_268 :
    m9t06_06a_odBoxOk 3
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_269 :
    m9t06_06a_odBoxOk 3
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_270 :
    m9t06_06a_odBoxOk 3
      ⟨1907, 1971, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_271 :
    m9t06_06a_odBoxOk 3
      ⟨1971, 2035, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_272 :
    m9t06_06a_odBoxOk 3
      ⟨2035, 2099, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_273 :
    m9t06_06a_odBoxOk 3
      ⟨2099, 2163, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_274 :
    m9t06_06a_odBoxOk 3
      ⟨2163, 2227, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_275 :
    m9t06_06a_odBoxOk 3
      ⟨2227, 2291, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_276 :
    m9t06_06a_odBoxOk 3
      ⟨2291, 2419, 64, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_277 :
    m9t06_06a_odBoxOk 3
      ⟨2419, 2547, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_278 :
    m9t06_06a_odBoxOk 3
      ⟨2547, 2675, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_279 :
    m9t06_06a_odBoxOk 3
      ⟨2675, 2803, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_280 :
    m9t06_06a_odBoxOk 3
      ⟨2803, 2931, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_281 :
    m9t06_06a_odBoxOk 3
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_06a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      312 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      4 1 (m9t06_06a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_59 <|
  hr
private theorem m9t06_06a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      423 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      312 64 (m9t06_06a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_119 <|
  hr
private theorem m9t06_06a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      543 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      423 64 (m9t06_06a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_179 <|
  hr
private theorem m9t06_06a_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      867 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      543 64 (m9t06_06a_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_239 <|
  hr
private theorem m9t06_06a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      867 64 m9t06_06a_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_06a_od3_281 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_06a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_06a_pPos m9t06_06a_pNeg m9t06_06a_pPosCol m9t06_06a_pNegCol
      1032 1033 2790 2791 2000 3
      48 1
      4 1 m9t06_06a_od3_boxes = true :=
  m9t06_06a_od3_ok_s0 <|
  m9t06_06a_od3_ok_s1 <|
  m9t06_06a_od3_ok_s2 <|
  m9t06_06a_od3_ok_s3 <|
  m9t06_06a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
