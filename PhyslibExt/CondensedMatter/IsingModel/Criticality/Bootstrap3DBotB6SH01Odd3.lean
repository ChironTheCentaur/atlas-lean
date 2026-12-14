/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH01Core

/-!
# Mixed Odd Chunk 3 for `[0.517,0.51735]x[1.39725,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6sh_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_01_od3_0 :
    b6sh_01_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_1 :
    b6sh_01_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_2 :
    b6sh_01_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_3 :
    b6sh_01_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_4 :
    b6sh_01_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_5 :
    b6sh_01_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_6 :
    b6sh_01_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_7 :
    b6sh_01_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_8 :
    b6sh_01_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_9 :
    b6sh_01_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_10 :
    b6sh_01_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_11 :
    b6sh_01_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_12 :
    b6sh_01_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_13 :
    b6sh_01_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_14 :
    b6sh_01_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_15 :
    b6sh_01_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_16 :
    b6sh_01_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_17 :
    b6sh_01_odBoxOk 3
      ⟨289, 290, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_18 :
    b6sh_01_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_19 :
    b6sh_01_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_20 :
    b6sh_01_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_21 :
    b6sh_01_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_22 :
    b6sh_01_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_23 :
    b6sh_01_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_24 :
    b6sh_01_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_25 :
    b6sh_01_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_26 :
    b6sh_01_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_27 :
    b6sh_01_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_28 :
    b6sh_01_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_29 :
    b6sh_01_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_30 :
    b6sh_01_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_31 :
    b6sh_01_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_32 :
    b6sh_01_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_33 :
    b6sh_01_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_34 :
    b6sh_01_odBoxOk 3
      ⟨596, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_35 :
    b6sh_01_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_36 :
    b6sh_01_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_37 :
    b6sh_01_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_38 :
    b6sh_01_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_39 :
    b6sh_01_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_40 :
    b6sh_01_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_41 :
    b6sh_01_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_42 :
    b6sh_01_odBoxOk 3
      ⟨302, 303, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_43 :
    b6sh_01_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_44 :
    b6sh_01_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_45 :
    b6sh_01_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_46 :
    b6sh_01_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_47 :
    b6sh_01_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_48 :
    b6sh_01_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_49 :
    b6sh_01_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_50 :
    b6sh_01_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_51 :
    b6sh_01_odBoxOk 3
      ⟨311, 313, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_52 :
    b6sh_01_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_53 :
    b6sh_01_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_54 :
    b6sh_01_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_55 :
    b6sh_01_odBoxOk 3
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_56 :
    b6sh_01_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_57 :
    b6sh_01_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_58 :
    b6sh_01_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_59 :
    b6sh_01_odBoxOk 3
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_60 :
    b6sh_01_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_61 :
    b6sh_01_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_62 :
    b6sh_01_odBoxOk 3
      ⟨333, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_63 :
    b6sh_01_odBoxOk 3
      ⟨337, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_64 :
    b6sh_01_odBoxOk 3
      ⟨341, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_65 :
    b6sh_01_odBoxOk 3
      ⟨345, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_66 :
    b6sh_01_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_67 :
    b6sh_01_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_68 :
    b6sh_01_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_69 :
    b6sh_01_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_70 :
    b6sh_01_odBoxOk 3
      ⟨365, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_71 :
    b6sh_01_odBoxOk 3
      ⟨369, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_72 :
    b6sh_01_odBoxOk 3
      ⟨373, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_73 :
    b6sh_01_odBoxOk 3
      ⟨377, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_74 :
    b6sh_01_odBoxOk 3
      ⟨381, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_75 :
    b6sh_01_odBoxOk 3
      ⟨385, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_76 :
    b6sh_01_odBoxOk 3
      ⟨389, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_77 :
    b6sh_01_odBoxOk 3
      ⟨393, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_78 :
    b6sh_01_odBoxOk 3
      ⟨397, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_79 :
    b6sh_01_odBoxOk 3
      ⟨401, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_80 :
    b6sh_01_odBoxOk 3
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_81 :
    b6sh_01_odBoxOk 3
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_82 :
    b6sh_01_odBoxOk 3
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_83 :
    b6sh_01_odBoxOk 3
      ⟨417, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_84 :
    b6sh_01_odBoxOk 3
      ⟨421, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_85 :
    b6sh_01_odBoxOk 3
      ⟨425, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_86 :
    b6sh_01_odBoxOk 3
      ⟨429, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_87 :
    b6sh_01_odBoxOk 3
      ⟨433, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_88 :
    b6sh_01_odBoxOk 3
      ⟨437, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_89 :
    b6sh_01_odBoxOk 3
      ⟨441, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_90 :
    b6sh_01_odBoxOk 3
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_91 :
    b6sh_01_odBoxOk 3
      ⟨449, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_92 :
    b6sh_01_odBoxOk 3
      ⟨453, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_93 :
    b6sh_01_odBoxOk 3
      ⟨457, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_94 :
    b6sh_01_odBoxOk 3
      ⟨461, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_95 :
    b6sh_01_odBoxOk 3
      ⟨465, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_96 :
    b6sh_01_odBoxOk 3
      ⟨469, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_97 :
    b6sh_01_odBoxOk 3
      ⟨473, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_98 :
    b6sh_01_odBoxOk 3
      ⟨477, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_99 :
    b6sh_01_odBoxOk 3
      ⟨479, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_100 :
    b6sh_01_odBoxOk 3
      ⟨481, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_101 :
    b6sh_01_odBoxOk 3
      ⟨483, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_102 :
    b6sh_01_odBoxOk 3
      ⟨485, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_103 :
    b6sh_01_odBoxOk 3
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_104 :
    b6sh_01_odBoxOk 3
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_105 :
    b6sh_01_odBoxOk 3
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_106 :
    b6sh_01_odBoxOk 3
      ⟨493, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_107 :
    b6sh_01_odBoxOk 3
      ⟨495, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_108 :
    b6sh_01_odBoxOk 3
      ⟨497, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_109 :
    b6sh_01_odBoxOk 3
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_110 :
    b6sh_01_odBoxOk 3
      ⟨501, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_111 :
    b6sh_01_odBoxOk 3
      ⟨503, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_112 :
    b6sh_01_odBoxOk 3
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_113 :
    b6sh_01_odBoxOk 3
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_114 :
    b6sh_01_odBoxOk 3
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_115 :
    b6sh_01_odBoxOk 3
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_116 :
    b6sh_01_odBoxOk 3
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_117 :
    b6sh_01_odBoxOk 3
      ⟨510, 511, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_118 :
    b6sh_01_odBoxOk 3
      ⟨511, 512, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_119 :
    b6sh_01_odBoxOk 3
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_120 :
    b6sh_01_odBoxOk 3
      ⟨513, 514, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_121 :
    b6sh_01_odBoxOk 3
      ⟨514, 515, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_122 :
    b6sh_01_odBoxOk 3
      ⟨515, 516, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_123 :
    b6sh_01_odBoxOk 3
      ⟨516, 517, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_124 :
    b6sh_01_odBoxOk 3
      ⟨517, 518, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_125 :
    b6sh_01_odBoxOk 3
      ⟨518, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_126 :
    b6sh_01_odBoxOk 3
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_127 :
    b6sh_01_odBoxOk 3
      ⟨520, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_128 :
    b6sh_01_odBoxOk 3
      ⟨521, 522, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_129 :
    b6sh_01_odBoxOk 3
      ⟨522, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_130 :
    b6sh_01_odBoxOk 3
      ⟨523, 524, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_131 :
    b6sh_01_odBoxOk 3
      ⟨262, 263, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_132 :
    b6sh_01_odBoxOk 3
      ⟨263, 264, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_133 :
    b6sh_01_odBoxOk 3
      ⟨264, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_134 :
    b6sh_01_odBoxOk 3
      ⟨265, 266, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_135 :
    b6sh_01_odBoxOk 3
      ⟨266, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_136 :
    b6sh_01_odBoxOk 3
      ⟨267, 268, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_137 :
    b6sh_01_odBoxOk 3
      ⟨268, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_138 :
    b6sh_01_odBoxOk 3
      ⟨269, 270, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_139 :
    b6sh_01_odBoxOk 3
      ⟨270, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_140 :
    b6sh_01_odBoxOk 3
      ⟨271, 272, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_141 :
    b6sh_01_odBoxOk 3
      ⟨136, 137, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_142 :
    b6sh_01_odBoxOk 3
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_143 :
    b6sh_01_odBoxOk 3
      ⟨138, 139, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_144 :
    b6sh_01_odBoxOk 3
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_145 :
    b6sh_01_odBoxOk 3
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_146 :
    b6sh_01_odBoxOk 3
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_147 :
    b6sh_01_odBoxOk 3
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_148 :
    b6sh_01_odBoxOk 3
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_149 :
    b6sh_01_odBoxOk 3
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_150 :
    b6sh_01_odBoxOk 3
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_151 :
    b6sh_01_odBoxOk 3
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_152 :
    b6sh_01_odBoxOk 3
      ⟨147, 149, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_153 :
    b6sh_01_odBoxOk 3
      ⟨149, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_154 :
    b6sh_01_odBoxOk 3
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_155 :
    b6sh_01_odBoxOk 3
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_156 :
    b6sh_01_odBoxOk 3
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_157 :
    b6sh_01_odBoxOk 3
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_158 :
    b6sh_01_odBoxOk 3
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_159 :
    b6sh_01_odBoxOk 3
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_160 :
    b6sh_01_odBoxOk 3
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_161 :
    b6sh_01_odBoxOk 3
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_162 :
    b6sh_01_odBoxOk 3
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_163 :
    b6sh_01_odBoxOk 3
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_164 :
    b6sh_01_odBoxOk 3
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_165 :
    b6sh_01_odBoxOk 3
      ⟨173, 177, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_166 :
    b6sh_01_odBoxOk 3
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_167 :
    b6sh_01_odBoxOk 3
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_168 :
    b6sh_01_odBoxOk 3
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_169 :
    b6sh_01_odBoxOk 3
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_170 :
    b6sh_01_odBoxOk 3
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_171 :
    b6sh_01_odBoxOk 3
      ⟨197, 201, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_172 :
    b6sh_01_odBoxOk 3
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_173 :
    b6sh_01_odBoxOk 3
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_174 :
    b6sh_01_odBoxOk 3
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_175 :
    b6sh_01_odBoxOk 3
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_176 :
    b6sh_01_odBoxOk 3
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_177 :
    b6sh_01_odBoxOk 3
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_178 :
    b6sh_01_odBoxOk 3
      ⟨225, 233, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_179 :
    b6sh_01_odBoxOk 3
      ⟨233, 241, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_180 :
    b6sh_01_odBoxOk 3
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_181 :
    b6sh_01_odBoxOk 3
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_182 :
    b6sh_01_odBoxOk 3
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_183 :
    b6sh_01_odBoxOk 3
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_184 :
    b6sh_01_odBoxOk 3
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_185 :
    b6sh_01_odBoxOk 3
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_186 :
    b6sh_01_odBoxOk 3
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_187 :
    b6sh_01_odBoxOk 3
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_188 :
    b6sh_01_odBoxOk 3
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_189 :
    b6sh_01_odBoxOk 3
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_190 :
    b6sh_01_odBoxOk 3
      ⟨321, 329, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_191 :
    b6sh_01_odBoxOk 3
      ⟨329, 345, 16, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_192 :
    b6sh_01_odBoxOk 3
      ⟨345, 361, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_193 :
    b6sh_01_odBoxOk 3
      ⟨361, 377, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_194 :
    b6sh_01_odBoxOk 3
      ⟨377, 393, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_195 :
    b6sh_01_odBoxOk 3
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_196 :
    b6sh_01_odBoxOk 3
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_197 :
    b6sh_01_odBoxOk 3
      ⟨425, 441, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_198 :
    b6sh_01_odBoxOk 3
      ⟨441, 457, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_199 :
    b6sh_01_odBoxOk 3
      ⟨457, 473, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_200 :
    b6sh_01_odBoxOk 3
      ⟨473, 489, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_201 :
    b6sh_01_odBoxOk 3
      ⟨489, 505, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_202 :
    b6sh_01_odBoxOk 3
      ⟨505, 521, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_203 :
    b6sh_01_odBoxOk 3
      ⟨521, 537, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_204 :
    b6sh_01_odBoxOk 3
      ⟨537, 553, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_205 :
    b6sh_01_odBoxOk 3
      ⟨553, 585, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_206 :
    b6sh_01_odBoxOk 3
      ⟨585, 617, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_207 :
    b6sh_01_odBoxOk 3
      ⟨617, 649, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_208 :
    b6sh_01_odBoxOk 3
      ⟨649, 681, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_209 :
    b6sh_01_odBoxOk 3
      ⟨681, 713, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_210 :
    b6sh_01_odBoxOk 3
      ⟨1426, 1481, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_211 :
    b6sh_01_odBoxOk 3
      ⟨1481, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_01_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      329 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      4 1 (b6sh_01_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_59 <|
  hr
private theorem b6sh_01_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      513 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      329 64 (b6sh_01_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_119 <|
  hr
private theorem b6sh_01_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      241 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      513 64 (b6sh_01_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_179 <|
  hr
private theorem b6sh_01_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      241 16 b6sh_01_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_01_od3_211 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_01_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_01_pPos b6sh_01_pNeg b6sh_01_pPosCol b6sh_01_pNegCol
      10340 10347 27945 27950 20000 3
      48 1
      4 1 b6sh_01_od3_boxes = true :=
  b6sh_01_od3_ok_s0 <|
  b6sh_01_od3_ok_s1 <|
  b6sh_01_od3_ok_s2 <|
  b6sh_01_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
