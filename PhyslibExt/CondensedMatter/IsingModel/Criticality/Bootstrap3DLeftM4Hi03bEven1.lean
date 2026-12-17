/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi03bCore

/-!
# Mixed Even Chunk 1 for `[0.5065,0.507]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m4hi_03b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_03b_ev2_0 :
    m4hi_03b_evBoxOk 2 ⟨192, 193, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_1 :
    m4hi_03b_evBoxOk 2 ⟨193, 194, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_2 :
    m4hi_03b_evBoxOk 2 ⟨97, 98, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_3 :
    m4hi_03b_evBoxOk 2 ⟨98, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_4 :
    m4hi_03b_evBoxOk 2 ⟨99, 100, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_5 :
    m4hi_03b_evBoxOk 2 ⟨100, 101, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_6 :
    m4hi_03b_evBoxOk 2 ⟨101, 102, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_7 :
    m4hi_03b_evBoxOk 2 ⟨102, 103, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_8 :
    m4hi_03b_evBoxOk 2 ⟨103, 104, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_9 :
    m4hi_03b_evBoxOk 2 ⟨104, 105, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_10 :
    m4hi_03b_evBoxOk 2 ⟨105, 106, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_11 :
    m4hi_03b_evBoxOk 2 ⟨53, 54, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_12 :
    m4hi_03b_evBoxOk 2 ⟨54, 55, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_13 :
    m4hi_03b_evBoxOk 2 ⟨55, 56, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_14 :
    m4hi_03b_evBoxOk 2 ⟨56, 57, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_15 :
    m4hi_03b_evBoxOk 2 ⟨57, 58, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_16 :
    m4hi_03b_evBoxOk 2 ⟨58, 59, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_17 :
    m4hi_03b_evBoxOk 2 ⟨59, 60, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_18 :
    m4hi_03b_evBoxOk 2 ⟨60, 61, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_19 :
    m4hi_03b_evBoxOk 2 ⟨61, 62, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_20 :
    m4hi_03b_evBoxOk 2 ⟨124, 125, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_21 :
    m4hi_03b_evBoxOk 2 ⟨125, 126, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_22 :
    m4hi_03b_evBoxOk 2 ⟨126, 127, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_23 :
    m4hi_03b_evBoxOk 2 ⟨127, 128, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_24 :
    m4hi_03b_evBoxOk 2 ⟨128, 129, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_25 :
    m4hi_03b_evBoxOk 2 ⟨129, 130, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_26 :
    m4hi_03b_evBoxOk 2 ⟨130, 131, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_27 :
    m4hi_03b_evBoxOk 2 ⟨131, 132, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_28 :
    m4hi_03b_evBoxOk 2 ⟨132, 133, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_29 :
    m4hi_03b_evBoxOk 2 ⟨133, 134, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_30 :
    m4hi_03b_evBoxOk 2 ⟨134, 135, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_31 :
    m4hi_03b_evBoxOk 2 ⟨135, 136, 32, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_32 :
    m4hi_03b_evBoxOk 2 ⟨272, 273, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_33 :
    m4hi_03b_evBoxOk 2 ⟨273, 274, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_34 :
    m4hi_03b_evBoxOk 2 ⟨274, 275, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_35 :
    m4hi_03b_evBoxOk 2 ⟨275, 276, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_36 :
    m4hi_03b_evBoxOk 2 ⟨276, 277, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_37 :
    m4hi_03b_evBoxOk 2 ⟨277, 278, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_38 :
    m4hi_03b_evBoxOk 2 ⟨278, 279, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_39 :
    m4hi_03b_evBoxOk 2 ⟨279, 280, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_40 :
    m4hi_03b_evBoxOk 2 ⟨280, 281, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_41 :
    m4hi_03b_evBoxOk 2 ⟨562, 563, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_42 :
    m4hi_03b_evBoxOk 2 ⟨563, 564, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_43 :
    m4hi_03b_evBoxOk 2 ⟨564, 565, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_44 :
    m4hi_03b_evBoxOk 2 ⟨565, 566, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_45 :
    m4hi_03b_evBoxOk 2 ⟨566, 567, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_46 :
    m4hi_03b_evBoxOk 2 ⟨567, 568, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_47 :
    m4hi_03b_evBoxOk 2 ⟨568, 569, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_48 :
    m4hi_03b_evBoxOk 2 ⟨569, 570, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_49 :
    m4hi_03b_evBoxOk 2 ⟨570, 571, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_50 :
    m4hi_03b_evBoxOk 2 ⟨571, 572, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_51 :
    m4hi_03b_evBoxOk 2 ⟨286, 287, 64, 18, 8, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_52 :
    m4hi_03b_evBoxOk 2 ⟨287, 288, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_53 :
    m4hi_03b_evBoxOk 2 ⟨288, 289, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_54 :
    m4hi_03b_evBoxOk 2 ⟨289, 290, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_55 :
    m4hi_03b_evBoxOk 2 ⟨290, 291, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_56 :
    m4hi_03b_evBoxOk 2 ⟨291, 292, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_57 :
    m4hi_03b_evBoxOk 2 ⟨292, 293, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_58 :
    m4hi_03b_evBoxOk 2 ⟨293, 294, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_59 :
    m4hi_03b_evBoxOk 2 ⟨294, 295, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_60 :
    m4hi_03b_evBoxOk 2 ⟨295, 296, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_61 :
    m4hi_03b_evBoxOk 2 ⟨296, 297, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_62 :
    m4hi_03b_evBoxOk 2 ⟨297, 299, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_63 :
    m4hi_03b_evBoxOk 2 ⟨299, 301, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_64 :
    m4hi_03b_evBoxOk 2 ⟨301, 303, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_65 :
    m4hi_03b_evBoxOk 2 ⟨303, 305, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_66 :
    m4hi_03b_evBoxOk 2 ⟨305, 307, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_67 :
    m4hi_03b_evBoxOk 2 ⟨307, 309, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_68 :
    m4hi_03b_evBoxOk 2 ⟨309, 311, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_69 :
    m4hi_03b_evBoxOk 2 ⟨311, 313, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_70 :
    m4hi_03b_evBoxOk 2 ⟨313, 315, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_71 :
    m4hi_03b_evBoxOk 2 ⟨315, 317, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_72 :
    m4hi_03b_evBoxOk 2 ⟨317, 319, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_73 :
    m4hi_03b_evBoxOk 2 ⟨319, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_74 :
    m4hi_03b_evBoxOk 2 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_75 :
    m4hi_03b_evBoxOk 2 ⟨323, 325, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_76 :
    m4hi_03b_evBoxOk 2 ⟨325, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_77 :
    m4hi_03b_evBoxOk 2 ⟨327, 329, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_78 :
    m4hi_03b_evBoxOk 2 ⟨329, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_79 :
    m4hi_03b_evBoxOk 2 ⟨331, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_80 :
    m4hi_03b_evBoxOk 2 ⟨333, 337, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_81 :
    m4hi_03b_evBoxOk 2 ⟨337, 341, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_82 :
    m4hi_03b_evBoxOk 2 ⟨341, 345, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_83 :
    m4hi_03b_evBoxOk 2 ⟨345, 349, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_84 :
    m4hi_03b_evBoxOk 2 ⟨349, 353, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_85 :
    m4hi_03b_evBoxOk 2 ⟨353, 357, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_86 :
    m4hi_03b_evBoxOk 2 ⟨357, 361, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_87 :
    m4hi_03b_evBoxOk 2 ⟨361, 365, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_88 :
    m4hi_03b_evBoxOk 2 ⟨365, 369, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_89 :
    m4hi_03b_evBoxOk 2 ⟨369, 373, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_90 :
    m4hi_03b_evBoxOk 2 ⟨373, 377, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_91 :
    m4hi_03b_evBoxOk 2 ⟨377, 381, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_92 :
    m4hi_03b_evBoxOk 2 ⟨381, 385, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_93 :
    m4hi_03b_evBoxOk 2 ⟨385, 389, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_94 :
    m4hi_03b_evBoxOk 2 ⟨389, 393, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_95 :
    m4hi_03b_evBoxOk 2 ⟨393, 397, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_96 :
    m4hi_03b_evBoxOk 2 ⟨397, 401, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_97 :
    m4hi_03b_evBoxOk 2 ⟨401, 405, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_98 :
    m4hi_03b_evBoxOk 2 ⟨405, 409, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_99 :
    m4hi_03b_evBoxOk 2 ⟨409, 413, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_100 :
    m4hi_03b_evBoxOk 2 ⟨413, 417, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_101 :
    m4hi_03b_evBoxOk 2 ⟨417, 421, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_102 :
    m4hi_03b_evBoxOk 2 ⟨421, 425, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_103 :
    m4hi_03b_evBoxOk 2 ⟨425, 429, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_104 :
    m4hi_03b_evBoxOk 2 ⟨429, 433, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_105 :
    m4hi_03b_evBoxOk 2 ⟨433, 437, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_106 :
    m4hi_03b_evBoxOk 2 ⟨437, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_107 :
    m4hi_03b_evBoxOk 2 ⟨441, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_108 :
    m4hi_03b_evBoxOk 2 ⟨445, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_109 :
    m4hi_03b_evBoxOk 2 ⟨449, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_110 :
    m4hi_03b_evBoxOk 2 ⟨453, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_111 :
    m4hi_03b_evBoxOk 2 ⟨457, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_112 :
    m4hi_03b_evBoxOk 2 ⟨461, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_113 :
    m4hi_03b_evBoxOk 2 ⟨465, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_114 :
    m4hi_03b_evBoxOk 2 ⟨469, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_115 :
    m4hi_03b_evBoxOk 2 ⟨473, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_116 :
    m4hi_03b_evBoxOk 2 ⟨477, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_117 :
    m4hi_03b_evBoxOk 2 ⟨481, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_118 :
    m4hi_03b_evBoxOk 2 ⟨485, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_119 :
    m4hi_03b_evBoxOk 2 ⟨489, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_120 :
    m4hi_03b_evBoxOk 2 ⟨493, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_121 :
    m4hi_03b_evBoxOk 2 ⟨497, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_122 :
    m4hi_03b_evBoxOk 2 ⟨501, 509, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_123 :
    m4hi_03b_evBoxOk 2 ⟨509, 517, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_124 :
    m4hi_03b_evBoxOk 2 ⟨517, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_125 :
    m4hi_03b_evBoxOk 2 ⟨525, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_126 :
    m4hi_03b_evBoxOk 2 ⟨533, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_127 :
    m4hi_03b_evBoxOk 2 ⟨541, 549, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_128 :
    m4hi_03b_evBoxOk 2 ⟨549, 557, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_129 :
    m4hi_03b_evBoxOk 2 ⟨557, 565, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_130 :
    m4hi_03b_evBoxOk 2 ⟨565, 573, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_131 :
    m4hi_03b_evBoxOk 2 ⟨573, 581, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_132 :
    m4hi_03b_evBoxOk 2 ⟨581, 589, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_133 :
    m4hi_03b_evBoxOk 2 ⟨589, 597, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_134 :
    m4hi_03b_evBoxOk 2 ⟨597, 605, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_135 :
    m4hi_03b_evBoxOk 2 ⟨605, 613, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_136 :
    m4hi_03b_evBoxOk 2 ⟨613, 629, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_137 :
    m4hi_03b_evBoxOk 2 ⟨629, 645, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_138 :
    m4hi_03b_evBoxOk 2 ⟨645, 661, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_139 :
    m4hi_03b_evBoxOk 2 ⟨661, 677, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_140 :
    m4hi_03b_evBoxOk 2 ⟨677, 693, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_141 :
    m4hi_03b_evBoxOk 2 ⟨693, 709, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_142 :
    m4hi_03b_evBoxOk 2 ⟨709, 725, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_143 :
    m4hi_03b_evBoxOk 2 ⟨725, 741, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_144 :
    m4hi_03b_evBoxOk 2 ⟨741, 757, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_145 :
    m4hi_03b_evBoxOk 2 ⟨757, 773, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_146 :
    m4hi_03b_evBoxOk 2 ⟨773, 789, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_147 :
    m4hi_03b_evBoxOk 2 ⟨789, 805, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_148 :
    m4hi_03b_evBoxOk 2 ⟨805, 821, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_149 :
    m4hi_03b_evBoxOk 2 ⟨821, 837, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_150 :
    m4hi_03b_evBoxOk 2 ⟨837, 853, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_151 :
    m4hi_03b_evBoxOk 2 ⟨853, 885, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_152 :
    m4hi_03b_evBoxOk 2 ⟨885, 917, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_153 :
    m4hi_03b_evBoxOk 2 ⟨917, 949, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_154 :
    m4hi_03b_evBoxOk 2 ⟨949, 981, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_155 :
    m4hi_03b_evBoxOk 2 ⟨981, 1013, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_156 :
    m4hi_03b_evBoxOk 2 ⟨1013, 1045, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_157 :
    m4hi_03b_evBoxOk 2 ⟨1045, 1077, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_158 :
    m4hi_03b_evBoxOk 2 ⟨1077, 1109, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_159 :
    m4hi_03b_evBoxOk 2 ⟨1109, 1141, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_160 :
    m4hi_03b_evBoxOk 2 ⟨1141, 1173, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_161 :
    m4hi_03b_evBoxOk 2 ⟨1173, 1205, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_162 :
    m4hi_03b_evBoxOk 2 ⟨1205, 1237, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_163 :
    m4hi_03b_evBoxOk 2 ⟨1237, 1269, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_164 :
    m4hi_03b_evBoxOk 2 ⟨1269, 1301, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_165 :
    m4hi_03b_evBoxOk 2 ⟨1301, 1333, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_166 :
    m4hi_03b_evBoxOk 2 ⟨1333, 1397, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_167 :
    m4hi_03b_evBoxOk 2 ⟨1397, 1461, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_168 :
    m4hi_03b_evBoxOk 2 ⟨1461, 1525, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_169 :
    m4hi_03b_evBoxOk 2 ⟨1525, 1589, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_170 :
    m4hi_03b_evBoxOk 2 ⟨1589, 1653, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_171 :
    m4hi_03b_evBoxOk 2 ⟨1653, 1717, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_172 :
    m4hi_03b_evBoxOk 2 ⟨1717, 1781, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_173 :
    m4hi_03b_evBoxOk 2 ⟨1781, 1845, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_174 :
    m4hi_03b_evBoxOk 2 ⟨1845, 1909, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_175 :
    m4hi_03b_evBoxOk 2 ⟨1909, 1973, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_176 :
    m4hi_03b_evBoxOk 2 ⟨1973, 2037, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_177 :
    m4hi_03b_evBoxOk 2 ⟨2037, 2101, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_178 :
    m4hi_03b_evBoxOk 2 ⟨2101, 2165, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_179 :
    m4hi_03b_evBoxOk 2 ⟨2165, 2229, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_180 :
    m4hi_03b_evBoxOk 2 ⟨2229, 2293, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_181 :
    m4hi_03b_evBoxOk 2 ⟨2293, 2357, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_182 :
    m4hi_03b_evBoxOk 2 ⟨2357, 2421, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_183 :
    m4hi_03b_evBoxOk 2 ⟨2421, 2549, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_184 :
    m4hi_03b_evBoxOk 2 ⟨2549, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_03b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      295 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      3 1 (m4hi_03b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_59 <|
  hr
private theorem m4hi_03b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      493 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      295 64 (m4hi_03b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_119 <|
  hr
private theorem m4hi_03b_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      2229 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      493 64 (m4hi_03b_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_179 <|
  hr
private theorem m4hi_03b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      2229 64 m4hi_03b_ev2_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_03b_ev2_184 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_03b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03b_m11 m4hi_03b_m12 m4hi_03b_m22
      m4hi_03b_m11Col m4hi_03b_m12Col m4hi_03b_m22Col
      m4hi_03b_hsI m4hi_03b_hσI m4hi_03b_heI
      2 40 1
      3 1 m4hi_03b_ev2_boxes = true :=
  m4hi_03b_ev2_ok_s0 <|
  m4hi_03b_ev2_ok_s1 <|
  m4hi_03b_ev2_ok_s2 <|
  m4hi_03b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
