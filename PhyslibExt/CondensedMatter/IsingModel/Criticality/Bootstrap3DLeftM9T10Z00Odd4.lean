/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T10Z00Core

/-!
# Mixed Odd Chunk 4 for `[0.516875,0.517]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t10z_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10z_00_od4_0 :
    m9t10z_00_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_1 :
    m9t10z_00_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_2 :
    m9t10z_00_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_3 :
    m9t10z_00_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_4 :
    m9t10z_00_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_5 :
    m9t10z_00_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_6 :
    m9t10z_00_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_7 :
    m9t10z_00_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_8 :
    m9t10z_00_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_9 :
    m9t10z_00_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_10 :
    m9t10z_00_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_11 :
    m9t10z_00_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_12 :
    m9t10z_00_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_13 :
    m9t10z_00_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_14 :
    m9t10z_00_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_15 :
    m9t10z_00_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_16 :
    m9t10z_00_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_17 :
    m9t10z_00_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_18 :
    m9t10z_00_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_19 :
    m9t10z_00_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_20 :
    m9t10z_00_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_21 :
    m9t10z_00_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_22 :
    m9t10z_00_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_23 :
    m9t10z_00_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_24 :
    m9t10z_00_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_25 :
    m9t10z_00_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_26 :
    m9t10z_00_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_27 :
    m9t10z_00_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_28 :
    m9t10z_00_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_29 :
    m9t10z_00_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_30 :
    m9t10z_00_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_31 :
    m9t10z_00_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_32 :
    m9t10z_00_odBoxOk 4
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_33 :
    m9t10z_00_odBoxOk 4
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_34 :
    m9t10z_00_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_35 :
    m9t10z_00_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_36 :
    m9t10z_00_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_37 :
    m9t10z_00_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_38 :
    m9t10z_00_odBoxOk 4
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_39 :
    m9t10z_00_odBoxOk 4
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_40 :
    m9t10z_00_odBoxOk 4
      ⟨413, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_41 :
    m9t10z_00_odBoxOk 4
      ⟨417, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_42 :
    m9t10z_00_odBoxOk 4
      ⟨421, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_43 :
    m9t10z_00_odBoxOk 4
      ⟨425, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_44 :
    m9t10z_00_odBoxOk 4
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_45 :
    m9t10z_00_odBoxOk 4
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_46 :
    m9t10z_00_odBoxOk 4
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_47 :
    m9t10z_00_odBoxOk 4
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_48 :
    m9t10z_00_odBoxOk 4
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_49 :
    m9t10z_00_odBoxOk 4
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_50 :
    m9t10z_00_odBoxOk 4
      ⟨453, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_51 :
    m9t10z_00_odBoxOk 4
      ⟨457, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_52 :
    m9t10z_00_odBoxOk 4
      ⟨461, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_53 :
    m9t10z_00_odBoxOk 4
      ⟨465, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_54 :
    m9t10z_00_odBoxOk 4
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_55 :
    m9t10z_00_odBoxOk 4
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_56 :
    m9t10z_00_odBoxOk 4
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_57 :
    m9t10z_00_odBoxOk 4
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_58 :
    m9t10z_00_odBoxOk 4
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_59 :
    m9t10z_00_odBoxOk 4
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_60 :
    m9t10z_00_odBoxOk 4
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_61 :
    m9t10z_00_odBoxOk 4
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_62 :
    m9t10z_00_odBoxOk 4
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_63 :
    m9t10z_00_odBoxOk 4
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_64 :
    m9t10z_00_odBoxOk 4
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_65 :
    m9t10z_00_odBoxOk 4
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_66 :
    m9t10z_00_odBoxOk 4
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_67 :
    m9t10z_00_odBoxOk 4
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_68 :
    m9t10z_00_odBoxOk 4
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_69 :
    m9t10z_00_odBoxOk 4
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_70 :
    m9t10z_00_odBoxOk 4
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_71 :
    m9t10z_00_odBoxOk 4
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_72 :
    m9t10z_00_odBoxOk 4
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_73 :
    m9t10z_00_odBoxOk 4
      ⟨545, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_74 :
    m9t10z_00_odBoxOk 4
      ⟨549, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_75 :
    m9t10z_00_odBoxOk 4
      ⟨553, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_76 :
    m9t10z_00_odBoxOk 4
      ⟨557, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_77 :
    m9t10z_00_odBoxOk 4
      ⟨561, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_78 :
    m9t10z_00_odBoxOk 4
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_79 :
    m9t10z_00_odBoxOk 4
      ⟨569, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_80 :
    m9t10z_00_odBoxOk 4
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_81 :
    m9t10z_00_odBoxOk 4
      ⟨577, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_82 :
    m9t10z_00_odBoxOk 4
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_83 :
    m9t10z_00_odBoxOk 4
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_84 :
    m9t10z_00_odBoxOk 4
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_85 :
    m9t10z_00_odBoxOk 4
      ⟨593, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_86 :
    m9t10z_00_odBoxOk 4
      ⟨597, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_87 :
    m9t10z_00_odBoxOk 4
      ⟨601, 605, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_88 :
    m9t10z_00_odBoxOk 4
      ⟨605, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_89 :
    m9t10z_00_odBoxOk 4
      ⟨607, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_90 :
    m9t10z_00_odBoxOk 4
      ⟨609, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_91 :
    m9t10z_00_odBoxOk 4
      ⟨611, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_92 :
    m9t10z_00_odBoxOk 4
      ⟨613, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_93 :
    m9t10z_00_odBoxOk 4
      ⟨615, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_94 :
    m9t10z_00_odBoxOk 4
      ⟨617, 619, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_95 :
    m9t10z_00_odBoxOk 4
      ⟨619, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_96 :
    m9t10z_00_odBoxOk 4
      ⟨621, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_97 :
    m9t10z_00_odBoxOk 4
      ⟨623, 625, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_98 :
    m9t10z_00_odBoxOk 4
      ⟨625, 627, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_99 :
    m9t10z_00_odBoxOk 4
      ⟨627, 629, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_100 :
    m9t10z_00_odBoxOk 4
      ⟨629, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_101 :
    m9t10z_00_odBoxOk 4
      ⟨631, 635, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_102 :
    m9t10z_00_odBoxOk 4
      ⟨635, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_103 :
    m9t10z_00_odBoxOk 4
      ⟨639, 643, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_104 :
    m9t10z_00_odBoxOk 4
      ⟨643, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_105 :
    m9t10z_00_odBoxOk 4
      ⟨647, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_106 :
    m9t10z_00_odBoxOk 4
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_107 :
    m9t10z_00_odBoxOk 4
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_108 :
    m9t10z_00_odBoxOk 4
      ⟨659, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_109 :
    m9t10z_00_odBoxOk 4
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_110 :
    m9t10z_00_odBoxOk 4
      ⟨667, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_111 :
    m9t10z_00_odBoxOk 4
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_112 :
    m9t10z_00_odBoxOk 4
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_113 :
    m9t10z_00_odBoxOk 4
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_114 :
    m9t10z_00_odBoxOk 4
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_115 :
    m9t10z_00_odBoxOk 4
      ⟨687, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_116 :
    m9t10z_00_odBoxOk 4
      ⟨695, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_117 :
    m9t10z_00_odBoxOk 4
      ⟨703, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_118 :
    m9t10z_00_odBoxOk 4
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_119 :
    m9t10z_00_odBoxOk 4
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_120 :
    m9t10z_00_odBoxOk 4
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_121 :
    m9t10z_00_odBoxOk 4
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_122 :
    m9t10z_00_odBoxOk 4
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_123 :
    m9t10z_00_odBoxOk 4
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_124 :
    m9t10z_00_odBoxOk 4
      ⟨759, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_125 :
    m9t10z_00_odBoxOk 4
      ⟨767, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_126 :
    m9t10z_00_odBoxOk 4
      ⟨775, 783, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_127 :
    m9t10z_00_odBoxOk 4
      ⟨783, 799, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_128 :
    m9t10z_00_odBoxOk 4
      ⟨799, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_129 :
    m9t10z_00_odBoxOk 4
      ⟨815, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_130 :
    m9t10z_00_odBoxOk 4
      ⟨831, 847, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_131 :
    m9t10z_00_odBoxOk 4
      ⟨847, 863, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_132 :
    m9t10z_00_odBoxOk 4
      ⟨863, 879, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_133 :
    m9t10z_00_odBoxOk 4
      ⟨879, 895, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_134 :
    m9t10z_00_odBoxOk 4
      ⟨895, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_135 :
    m9t10z_00_odBoxOk 4
      ⟨911, 927, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_136 :
    m9t10z_00_odBoxOk 4
      ⟨927, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_137 :
    m9t10z_00_odBoxOk 4
      ⟨943, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_138 :
    m9t10z_00_odBoxOk 4
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_139 :
    m9t10z_00_odBoxOk 4
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_140 :
    m9t10z_00_odBoxOk 4
      ⟨991, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_141 :
    m9t10z_00_odBoxOk 4
      ⟨1007, 1039, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_142 :
    m9t10z_00_odBoxOk 4
      ⟨1039, 1071, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_143 :
    m9t10z_00_odBoxOk 4
      ⟨1071, 1103, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_144 :
    m9t10z_00_odBoxOk 4
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_145 :
    m9t10z_00_odBoxOk 4
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_146 :
    m9t10z_00_odBoxOk 4
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_147 :
    m9t10z_00_odBoxOk 4
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_148 :
    m9t10z_00_odBoxOk 4
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_149 :
    m9t10z_00_odBoxOk 4
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_150 :
    m9t10z_00_odBoxOk 4
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_151 :
    m9t10z_00_odBoxOk 4
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_152 :
    m9t10z_00_odBoxOk 4
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_153 :
    m9t10z_00_odBoxOk 4
      ⟨1391, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_154 :
    m9t10z_00_odBoxOk 4
      ⟨1423, 1455, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_155 :
    m9t10z_00_odBoxOk 4
      ⟨1455, 1487, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_156 :
    m9t10z_00_odBoxOk 4
      ⟨1487, 1551, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_157 :
    m9t10z_00_odBoxOk 4
      ⟨1551, 1615, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_158 :
    m9t10z_00_odBoxOk 4
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_159 :
    m9t10z_00_odBoxOk 4
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_160 :
    m9t10z_00_odBoxOk 4
      ⟨1743, 1807, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_161 :
    m9t10z_00_odBoxOk 4
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_162 :
    m9t10z_00_odBoxOk 4
      ⟨1871, 1935, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_163 :
    m9t10z_00_odBoxOk 4
      ⟨1935, 1999, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_164 :
    m9t10z_00_odBoxOk 4
      ⟨1999, 2063, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_165 :
    m9t10z_00_odBoxOk 4
      ⟨2063, 2127, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_166 :
    m9t10z_00_odBoxOk 4
      ⟨2127, 2191, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_167 :
    m9t10z_00_odBoxOk 4
      ⟨2191, 2255, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_168 :
    m9t10z_00_odBoxOk 4
      ⟨2255, 2319, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_169 :
    m9t10z_00_odBoxOk 4
      ⟨2319, 2383, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_170 :
    m9t10z_00_odBoxOk 4
      ⟨2383, 2447, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_171 :
    m9t10z_00_odBoxOk 4
      ⟨2447, 2575, 64, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_172 :
    m9t10z_00_odBoxOk 4
      ⟨2575, 2703, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_173 :
    m9t10z_00_odBoxOk 4
      ⟨2703, 2831, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_174 :
    m9t10z_00_odBoxOk 4
      ⟨5662, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_175 :
    m9t10z_00_odBoxOk 4
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10z_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      493 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      5 1 (m9t10z_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_59 <|
  hr
private theorem m9t10z_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      727 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      493 64 (m9t10z_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_119 <|
  hr
private theorem m9t10z_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      727 64 m9t10z_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10z_00_od4_175 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10z_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10z_00_pPos m9t10z_00_pNeg m9t10z_00_pPosCol m9t10z_00_pNegCol
      4135 4136 11216 11218 8000 4
      48 1
      5 1 m9t10z_00_od4_boxes = true :=
  m9t10z_00_od4_ok_s0 <|
  m9t10z_00_od4_ok_s1 <|
  m9t10z_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
