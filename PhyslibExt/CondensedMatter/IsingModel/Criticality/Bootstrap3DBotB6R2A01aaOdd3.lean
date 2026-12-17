/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A01aaCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.517175]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2a_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_01aa_od3_0 :
    b6r2a_01aa_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_1 :
    b6r2a_01aa_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_2 :
    b6r2a_01aa_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_3 :
    b6r2a_01aa_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_4 :
    b6r2a_01aa_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_5 :
    b6r2a_01aa_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_6 :
    b6r2a_01aa_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_7 :
    b6r2a_01aa_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_8 :
    b6r2a_01aa_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_9 :
    b6r2a_01aa_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_10 :
    b6r2a_01aa_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_11 :
    b6r2a_01aa_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_12 :
    b6r2a_01aa_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_13 :
    b6r2a_01aa_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_14 :
    b6r2a_01aa_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_15 :
    b6r2a_01aa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_16 :
    b6r2a_01aa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_17 :
    b6r2a_01aa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_18 :
    b6r2a_01aa_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_19 :
    b6r2a_01aa_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_20 :
    b6r2a_01aa_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_21 :
    b6r2a_01aa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_22 :
    b6r2a_01aa_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_23 :
    b6r2a_01aa_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_24 :
    b6r2a_01aa_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_25 :
    b6r2a_01aa_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_26 :
    b6r2a_01aa_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_27 :
    b6r2a_01aa_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_28 :
    b6r2a_01aa_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_29 :
    b6r2a_01aa_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_30 :
    b6r2a_01aa_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_31 :
    b6r2a_01aa_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_32 :
    b6r2a_01aa_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_33 :
    b6r2a_01aa_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_34 :
    b6r2a_01aa_odBoxOk 3
      ⟨591, 592, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_35 :
    b6r2a_01aa_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_36 :
    b6r2a_01aa_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_37 :
    b6r2a_01aa_odBoxOk 3
      ⟨594, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_38 :
    b6r2a_01aa_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_39 :
    b6r2a_01aa_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_40 :
    b6r2a_01aa_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_41 :
    b6r2a_01aa_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_42 :
    b6r2a_01aa_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_43 :
    b6r2a_01aa_odBoxOk 3
      ⟨600, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_44 :
    b6r2a_01aa_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_45 :
    b6r2a_01aa_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_46 :
    b6r2a_01aa_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_47 :
    b6r2a_01aa_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_48 :
    b6r2a_01aa_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_49 :
    b6r2a_01aa_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_50 :
    b6r2a_01aa_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_51 :
    b6r2a_01aa_odBoxOk 3
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_52 :
    b6r2a_01aa_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_53 :
    b6r2a_01aa_odBoxOk 3
      ⟨305, 306, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_54 :
    b6r2a_01aa_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_55 :
    b6r2a_01aa_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_56 :
    b6r2a_01aa_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_57 :
    b6r2a_01aa_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_58 :
    b6r2a_01aa_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_59 :
    b6r2a_01aa_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_60 :
    b6r2a_01aa_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_61 :
    b6r2a_01aa_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_62 :
    b6r2a_01aa_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_63 :
    b6r2a_01aa_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_64 :
    b6r2a_01aa_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_65 :
    b6r2a_01aa_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_66 :
    b6r2a_01aa_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_67 :
    b6r2a_01aa_odBoxOk 3
      ⟨319, 321, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_68 :
    b6r2a_01aa_odBoxOk 3
      ⟨321, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_69 :
    b6r2a_01aa_odBoxOk 3
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_70 :
    b6r2a_01aa_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_71 :
    b6r2a_01aa_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_72 :
    b6r2a_01aa_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_73 :
    b6r2a_01aa_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_74 :
    b6r2a_01aa_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_75 :
    b6r2a_01aa_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_76 :
    b6r2a_01aa_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_77 :
    b6r2a_01aa_odBoxOk 3
      ⟨339, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_78 :
    b6r2a_01aa_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_79 :
    b6r2a_01aa_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_80 :
    b6r2a_01aa_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_81 :
    b6r2a_01aa_odBoxOk 3
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_82 :
    b6r2a_01aa_odBoxOk 3
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_83 :
    b6r2a_01aa_odBoxOk 3
      ⟨351, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_84 :
    b6r2a_01aa_odBoxOk 3
      ⟨353, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_85 :
    b6r2a_01aa_odBoxOk 3
      ⟨355, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_86 :
    b6r2a_01aa_odBoxOk 3
      ⟨357, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_87 :
    b6r2a_01aa_odBoxOk 3
      ⟨359, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_88 :
    b6r2a_01aa_odBoxOk 3
      ⟨361, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_89 :
    b6r2a_01aa_odBoxOk 3
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_90 :
    b6r2a_01aa_odBoxOk 3
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_91 :
    b6r2a_01aa_odBoxOk 3
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_92 :
    b6r2a_01aa_odBoxOk 3
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_93 :
    b6r2a_01aa_odBoxOk 3
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_94 :
    b6r2a_01aa_odBoxOk 3
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_95 :
    b6r2a_01aa_odBoxOk 3
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_96 :
    b6r2a_01aa_odBoxOk 3
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_97 :
    b6r2a_01aa_odBoxOk 3
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_98 :
    b6r2a_01aa_odBoxOk 3
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_99 :
    b6r2a_01aa_odBoxOk 3
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_100 :
    b6r2a_01aa_odBoxOk 3
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_101 :
    b6r2a_01aa_odBoxOk 3
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_102 :
    b6r2a_01aa_odBoxOk 3
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_103 :
    b6r2a_01aa_odBoxOk 3
      ⟨391, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_104 :
    b6r2a_01aa_odBoxOk 3
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_105 :
    b6r2a_01aa_odBoxOk 3
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_106 :
    b6r2a_01aa_odBoxOk 3
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_107 :
    b6r2a_01aa_odBoxOk 3
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_108 :
    b6r2a_01aa_odBoxOk 3
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_109 :
    b6r2a_01aa_odBoxOk 3
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_110 :
    b6r2a_01aa_odBoxOk 3
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_111 :
    b6r2a_01aa_odBoxOk 3
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_112 :
    b6r2a_01aa_odBoxOk 3
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_113 :
    b6r2a_01aa_odBoxOk 3
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_114 :
    b6r2a_01aa_odBoxOk 3
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_115 :
    b6r2a_01aa_odBoxOk 3
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_116 :
    b6r2a_01aa_odBoxOk 3
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_117 :
    b6r2a_01aa_odBoxOk 3
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_118 :
    b6r2a_01aa_odBoxOk 3
      ⟨421, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_119 :
    b6r2a_01aa_odBoxOk 3
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_120 :
    b6r2a_01aa_odBoxOk 3
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_121 :
    b6r2a_01aa_odBoxOk 3
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_122 :
    b6r2a_01aa_odBoxOk 3
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_123 :
    b6r2a_01aa_odBoxOk 3
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_124 :
    b6r2a_01aa_odBoxOk 3
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_125 :
    b6r2a_01aa_odBoxOk 3
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_126 :
    b6r2a_01aa_odBoxOk 3
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_127 :
    b6r2a_01aa_odBoxOk 3
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_128 :
    b6r2a_01aa_odBoxOk 3
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_129 :
    b6r2a_01aa_odBoxOk 3
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_130 :
    b6r2a_01aa_odBoxOk 3
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_131 :
    b6r2a_01aa_odBoxOk 3
      ⟨447, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_132 :
    b6r2a_01aa_odBoxOk 3
      ⟨449, 451, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_133 :
    b6r2a_01aa_odBoxOk 3
      ⟨451, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_134 :
    b6r2a_01aa_odBoxOk 3
      ⟨453, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_135 :
    b6r2a_01aa_odBoxOk 3
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_136 :
    b6r2a_01aa_odBoxOk 3
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_137 :
    b6r2a_01aa_odBoxOk 3
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_138 :
    b6r2a_01aa_odBoxOk 3
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_139 :
    b6r2a_01aa_odBoxOk 3
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_140 :
    b6r2a_01aa_odBoxOk 3
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_141 :
    b6r2a_01aa_odBoxOk 3
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_142 :
    b6r2a_01aa_odBoxOk 3
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_143 :
    b6r2a_01aa_odBoxOk 3
      ⟨471, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_144 :
    b6r2a_01aa_odBoxOk 3
      ⟨473, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_145 :
    b6r2a_01aa_odBoxOk 3
      ⟨475, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_146 :
    b6r2a_01aa_odBoxOk 3
      ⟨477, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_147 :
    b6r2a_01aa_odBoxOk 3
      ⟨479, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_148 :
    b6r2a_01aa_odBoxOk 3
      ⟨481, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_149 :
    b6r2a_01aa_odBoxOk 3
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_150 :
    b6r2a_01aa_odBoxOk 3
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_151 :
    b6r2a_01aa_odBoxOk 3
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_152 :
    b6r2a_01aa_odBoxOk 3
      ⟨489, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_153 :
    b6r2a_01aa_odBoxOk 3
      ⟨491, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_154 :
    b6r2a_01aa_odBoxOk 3
      ⟨493, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_155 :
    b6r2a_01aa_odBoxOk 3
      ⟨495, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_156 :
    b6r2a_01aa_odBoxOk 3
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_157 :
    b6r2a_01aa_odBoxOk 3
      ⟨499, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_158 :
    b6r2a_01aa_odBoxOk 3
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_159 :
    b6r2a_01aa_odBoxOk 3
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_160 :
    b6r2a_01aa_odBoxOk 3
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_161 :
    b6r2a_01aa_odBoxOk 3
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_162 :
    b6r2a_01aa_odBoxOk 3
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_163 :
    b6r2a_01aa_odBoxOk 3
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_164 :
    b6r2a_01aa_odBoxOk 3
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_165 :
    b6r2a_01aa_odBoxOk 3
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_166 :
    b6r2a_01aa_odBoxOk 3
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_167 :
    b6r2a_01aa_odBoxOk 3
      ⟨510, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_168 :
    b6r2a_01aa_odBoxOk 3
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_169 :
    b6r2a_01aa_odBoxOk 3
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_170 :
    b6r2a_01aa_odBoxOk 3
      ⟨513, 514, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_171 :
    b6r2a_01aa_odBoxOk 3
      ⟨514, 515, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_172 :
    b6r2a_01aa_odBoxOk 3
      ⟨515, 516, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_173 :
    b6r2a_01aa_odBoxOk 3
      ⟨516, 517, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_174 :
    b6r2a_01aa_odBoxOk 3
      ⟨517, 518, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_175 :
    b6r2a_01aa_odBoxOk 3
      ⟨518, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_176 :
    b6r2a_01aa_odBoxOk 3
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_177 :
    b6r2a_01aa_odBoxOk 3
      ⟨520, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_178 :
    b6r2a_01aa_odBoxOk 3
      ⟨521, 522, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_179 :
    b6r2a_01aa_odBoxOk 3
      ⟨522, 523, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_180 :
    b6r2a_01aa_odBoxOk 3
      ⟨523, 524, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_181 :
    b6r2a_01aa_odBoxOk 3
      ⟨524, 525, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_182 :
    b6r2a_01aa_odBoxOk 3
      ⟨525, 526, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_183 :
    b6r2a_01aa_odBoxOk 3
      ⟨526, 527, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_184 :
    b6r2a_01aa_odBoxOk 3
      ⟨527, 528, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_185 :
    b6r2a_01aa_odBoxOk 3
      ⟨528, 529, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_186 :
    b6r2a_01aa_odBoxOk 3
      ⟨529, 530, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_187 :
    b6r2a_01aa_odBoxOk 3
      ⟨530, 531, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_188 :
    b6r2a_01aa_odBoxOk 3
      ⟨531, 532, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_189 :
    b6r2a_01aa_odBoxOk 3
      ⟨532, 533, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_190 :
    b6r2a_01aa_odBoxOk 3
      ⟨533, 534, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_191 :
    b6r2a_01aa_odBoxOk 3
      ⟨534, 535, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_192 :
    b6r2a_01aa_odBoxOk 3
      ⟨535, 536, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_193 :
    b6r2a_01aa_odBoxOk 3
      ⟨536, 537, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_194 :
    b6r2a_01aa_odBoxOk 3
      ⟨537, 538, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_195 :
    b6r2a_01aa_odBoxOk 3
      ⟨538, 539, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_196 :
    b6r2a_01aa_odBoxOk 3
      ⟨539, 540, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_197 :
    b6r2a_01aa_odBoxOk 3
      ⟨540, 541, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_198 :
    b6r2a_01aa_odBoxOk 3
      ⟨541, 542, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_199 :
    b6r2a_01aa_odBoxOk 3
      ⟨542, 543, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_200 :
    b6r2a_01aa_odBoxOk 3
      ⟨543, 544, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_201 :
    b6r2a_01aa_odBoxOk 3
      ⟨544, 545, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_202 :
    b6r2a_01aa_odBoxOk 3
      ⟨545, 546, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_203 :
    b6r2a_01aa_odBoxOk 3
      ⟨546, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_204 :
    b6r2a_01aa_odBoxOk 3
      ⟨547, 549, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_205 :
    b6r2a_01aa_odBoxOk 3
      ⟨549, 551, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_206 :
    b6r2a_01aa_odBoxOk 3
      ⟨551, 553, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_207 :
    b6r2a_01aa_odBoxOk 3
      ⟨553, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_208 :
    b6r2a_01aa_odBoxOk 3
      ⟨555, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_209 :
    b6r2a_01aa_odBoxOk 3
      ⟨557, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_210 :
    b6r2a_01aa_odBoxOk 3
      ⟨559, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_211 :
    b6r2a_01aa_odBoxOk 3
      ⟨561, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_212 :
    b6r2a_01aa_odBoxOk 3
      ⟨563, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_213 :
    b6r2a_01aa_odBoxOk 3
      ⟨565, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_214 :
    b6r2a_01aa_odBoxOk 3
      ⟨567, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_215 :
    b6r2a_01aa_odBoxOk 3
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_216 :
    b6r2a_01aa_odBoxOk 3
      ⟨571, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_217 :
    b6r2a_01aa_odBoxOk 3
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_218 :
    b6r2a_01aa_odBoxOk 3
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_219 :
    b6r2a_01aa_odBoxOk 3
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_220 :
    b6r2a_01aa_odBoxOk 3
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_221 :
    b6r2a_01aa_odBoxOk 3
      ⟨581, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_222 :
    b6r2a_01aa_odBoxOk 3
      ⟨585, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_223 :
    b6r2a_01aa_odBoxOk 3
      ⟨589, 593, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_224 :
    b6r2a_01aa_odBoxOk 3
      ⟨593, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_225 :
    b6r2a_01aa_odBoxOk 3
      ⟨597, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_226 :
    b6r2a_01aa_odBoxOk 3
      ⟨601, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_227 :
    b6r2a_01aa_odBoxOk 3
      ⟨605, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_228 :
    b6r2a_01aa_odBoxOk 3
      ⟨609, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_229 :
    b6r2a_01aa_odBoxOk 3
      ⟨613, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_230 :
    b6r2a_01aa_odBoxOk 3
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_231 :
    b6r2a_01aa_odBoxOk 3
      ⟨621, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_232 :
    b6r2a_01aa_odBoxOk 3
      ⟨625, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_233 :
    b6r2a_01aa_odBoxOk 3
      ⟨629, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_234 :
    b6r2a_01aa_odBoxOk 3
      ⟨633, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_235 :
    b6r2a_01aa_odBoxOk 3
      ⟨637, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_236 :
    b6r2a_01aa_odBoxOk 3
      ⟨641, 645, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_237 :
    b6r2a_01aa_odBoxOk 3
      ⟨645, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_238 :
    b6r2a_01aa_odBoxOk 3
      ⟨649, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_239 :
    b6r2a_01aa_odBoxOk 3
      ⟨657, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_240 :
    b6r2a_01aa_odBoxOk 3
      ⟨665, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_241 :
    b6r2a_01aa_odBoxOk 3
      ⟨673, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_242 :
    b6r2a_01aa_odBoxOk 3
      ⟨681, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_243 :
    b6r2a_01aa_odBoxOk 3
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_244 :
    b6r2a_01aa_odBoxOk 3
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_245 :
    b6r2a_01aa_odBoxOk 3
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_246 :
    b6r2a_01aa_odBoxOk 3
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_247 :
    b6r2a_01aa_odBoxOk 3
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_248 :
    b6r2a_01aa_odBoxOk 3
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_249 :
    b6r2a_01aa_odBoxOk 3
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_250 :
    b6r2a_01aa_odBoxOk 3
      ⟨745, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_251 :
    b6r2a_01aa_odBoxOk 3
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_252 :
    b6r2a_01aa_odBoxOk 3
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_253 :
    b6r2a_01aa_odBoxOk 3
      ⟨769, 777, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_254 :
    b6r2a_01aa_odBoxOk 3
      ⟨777, 793, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_255 :
    b6r2a_01aa_odBoxOk 3
      ⟨793, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_256 :
    b6r2a_01aa_odBoxOk 3
      ⟨809, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_257 :
    b6r2a_01aa_odBoxOk 3
      ⟨825, 841, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_258 :
    b6r2a_01aa_odBoxOk 3
      ⟨841, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_259 :
    b6r2a_01aa_odBoxOk 3
      ⟨857, 873, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_260 :
    b6r2a_01aa_odBoxOk 3
      ⟨873, 889, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_261 :
    b6r2a_01aa_odBoxOk 3
      ⟨889, 905, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_262 :
    b6r2a_01aa_odBoxOk 3
      ⟨905, 921, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_263 :
    b6r2a_01aa_odBoxOk 3
      ⟨921, 937, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_264 :
    b6r2a_01aa_odBoxOk 3
      ⟨937, 953, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_265 :
    b6r2a_01aa_odBoxOk 3
      ⟨953, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_266 :
    b6r2a_01aa_odBoxOk 3
      ⟨969, 985, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_267 :
    b6r2a_01aa_odBoxOk 3
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_268 :
    b6r2a_01aa_odBoxOk 3
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_269 :
    b6r2a_01aa_odBoxOk 3
      ⟨1017, 1049, 64, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_270 :
    b6r2a_01aa_odBoxOk 3
      ⟨1049, 1081, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_271 :
    b6r2a_01aa_odBoxOk 3
      ⟨1081, 1113, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_272 :
    b6r2a_01aa_odBoxOk 3
      ⟨1113, 1145, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_273 :
    b6r2a_01aa_odBoxOk 3
      ⟨1145, 1177, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_274 :
    b6r2a_01aa_odBoxOk 3
      ⟨1177, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_275 :
    b6r2a_01aa_odBoxOk 3
      ⟨1209, 1241, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_276 :
    b6r2a_01aa_odBoxOk 3
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_277 :
    b6r2a_01aa_odBoxOk 3
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_278 :
    b6r2a_01aa_odBoxOk 3
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_279 :
    b6r2a_01aa_odBoxOk 3
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_280 :
    b6r2a_01aa_odBoxOk 3
      ⟨1369, 1401, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_281 :
    b6r2a_01aa_odBoxOk 3
      ⟨1401, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_282 :
    b6r2a_01aa_odBoxOk 3
      ⟨1433, 1465, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_283 :
    b6r2a_01aa_odBoxOk 3
      ⟨1465, 1497, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_284 :
    b6r2a_01aa_odBoxOk 3
      ⟨1497, 1529, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_285 :
    b6r2a_01aa_odBoxOk 3
      ⟨1529, 1593, 64, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_286 :
    b6r2a_01aa_odBoxOk 3
      ⟨1593, 1657, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_287 :
    b6r2a_01aa_odBoxOk 3
      ⟨1657, 1721, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_288 :
    b6r2a_01aa_odBoxOk 3
      ⟨1721, 1785, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_289 :
    b6r2a_01aa_odBoxOk 3
      ⟨1785, 1849, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_290 :
    b6r2a_01aa_odBoxOk 3
      ⟨1849, 1913, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_291 :
    b6r2a_01aa_odBoxOk 3
      ⟨1913, 1977, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_292 :
    b6r2a_01aa_odBoxOk 3
      ⟨1977, 2041, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_293 :
    b6r2a_01aa_odBoxOk 3
      ⟨2041, 2105, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_294 :
    b6r2a_01aa_odBoxOk 3
      ⟨2105, 2169, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_295 :
    b6r2a_01aa_odBoxOk 3
      ⟨2169, 2233, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_296 :
    b6r2a_01aa_odBoxOk 3
      ⟨2233, 2297, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_297 :
    b6r2a_01aa_odBoxOk 3
      ⟨2297, 2361, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_298 :
    b6r2a_01aa_odBoxOk 3
      ⟨2361, 2425, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_299 :
    b6r2a_01aa_odBoxOk 3
      ⟨2425, 2489, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_300 :
    b6r2a_01aa_odBoxOk 3
      ⟨2489, 2553, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_301 :
    b6r2a_01aa_odBoxOk 3
      ⟨2553, 2617, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_302 :
    b6r2a_01aa_odBoxOk 3
      ⟨2617, 2681, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_303 :
    b6r2a_01aa_odBoxOk 3
      ⟨2681, 2809, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_304 :
    b6r2a_01aa_odBoxOk 3
      ⟨2809, 2937, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_305 :
    b6r2a_01aa_odBoxOk 3
      ⟨2937, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_01aa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      312 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      4 1 (b6r2a_01aa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_59 <|
  hr
private theorem b6r2a_01aa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      425 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      312 64 (b6r2a_01aa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_119 <|
  hr
private theorem b6r2a_01aa_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      523 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      425 64 (b6r2a_01aa_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_179 <|
  hr
private theorem b6r2a_01aa_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      665 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      523 64 (b6r2a_01aa_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_239 <|
  hr
private theorem b6r2a_01aa_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      2489 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      665 64 (b6r2a_01aa_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_299 <|
  hr
private theorem b6r2a_01aa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      2489 64 b6r2a_01aa_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_01aa_od3_305 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_01aa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_01aa_pPos b6r2a_01aa_pNeg b6r2a_01aa_pPosCol b6r2a_01aa_pNegCol
      20680 20687 55920 55930 40000 3
      48 1
      4 1 b6r2a_01aa_od3_boxes = true :=
  b6r2a_01aa_od3_ok_s0 <|
  b6r2a_01aa_od3_ok_s1 <|
  b6r2a_01aa_od3_ok_s2 <|
  b6r2a_01aa_od3_ok_s3 <|
  b6r2a_01aa_od3_ok_s4 <|
  b6r2a_01aa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
