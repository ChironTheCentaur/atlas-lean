/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR06baCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.377188,1.377891]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hbbr_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_06ba_od4_0 :
    m7hbbr_06ba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_1 :
    m7hbbr_06ba_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_2 :
    m7hbbr_06ba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_3 :
    m7hbbr_06ba_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_4 :
    m7hbbr_06ba_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_5 :
    m7hbbr_06ba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_6 :
    m7hbbr_06ba_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_7 :
    m7hbbr_06ba_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_8 :
    m7hbbr_06ba_odBoxOk 4
      ⟨178, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_9 :
    m7hbbr_06ba_odBoxOk 4
      ⟨179, 180, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_10 :
    m7hbbr_06ba_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_11 :
    m7hbbr_06ba_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_12 :
    m7hbbr_06ba_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_13 :
    m7hbbr_06ba_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_14 :
    m7hbbr_06ba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_15 :
    m7hbbr_06ba_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_16 :
    m7hbbr_06ba_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_17 :
    m7hbbr_06ba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_18 :
    m7hbbr_06ba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_19 :
    m7hbbr_06ba_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_20 :
    m7hbbr_06ba_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_21 :
    m7hbbr_06ba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_22 :
    m7hbbr_06ba_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_23 :
    m7hbbr_06ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_24 :
    m7hbbr_06ba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_25 :
    m7hbbr_06ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_26 :
    m7hbbr_06ba_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_27 :
    m7hbbr_06ba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_28 :
    m7hbbr_06ba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_29 :
    m7hbbr_06ba_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_30 :
    m7hbbr_06ba_odBoxOk 4
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_31 :
    m7hbbr_06ba_odBoxOk 4
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_32 :
    m7hbbr_06ba_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_33 :
    m7hbbr_06ba_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_34 :
    m7hbbr_06ba_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_35 :
    m7hbbr_06ba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_36 :
    m7hbbr_06ba_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_37 :
    m7hbbr_06ba_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_38 :
    m7hbbr_06ba_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_39 :
    m7hbbr_06ba_odBoxOk 4
      ⟨400, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_40 :
    m7hbbr_06ba_odBoxOk 4
      ⟨401, 403, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_41 :
    m7hbbr_06ba_odBoxOk 4
      ⟨403, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_42 :
    m7hbbr_06ba_odBoxOk 4
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_43 :
    m7hbbr_06ba_odBoxOk 4
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_44 :
    m7hbbr_06ba_odBoxOk 4
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_45 :
    m7hbbr_06ba_odBoxOk 4
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_46 :
    m7hbbr_06ba_odBoxOk 4
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_47 :
    m7hbbr_06ba_odBoxOk 4
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_48 :
    m7hbbr_06ba_odBoxOk 4
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_49 :
    m7hbbr_06ba_odBoxOk 4
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_50 :
    m7hbbr_06ba_odBoxOk 4
      ⟨421, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_51 :
    m7hbbr_06ba_odBoxOk 4
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_52 :
    m7hbbr_06ba_odBoxOk 4
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_53 :
    m7hbbr_06ba_odBoxOk 4
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_54 :
    m7hbbr_06ba_odBoxOk 4
      ⟨429, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_55 :
    m7hbbr_06ba_odBoxOk 4
      ⟨433, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_56 :
    m7hbbr_06ba_odBoxOk 4
      ⟨437, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_57 :
    m7hbbr_06ba_odBoxOk 4
      ⟨441, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_58 :
    m7hbbr_06ba_odBoxOk 4
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_59 :
    m7hbbr_06ba_odBoxOk 4
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_60 :
    m7hbbr_06ba_odBoxOk 4
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_61 :
    m7hbbr_06ba_odBoxOk 4
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_62 :
    m7hbbr_06ba_odBoxOk 4
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_63 :
    m7hbbr_06ba_odBoxOk 4
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_64 :
    m7hbbr_06ba_odBoxOk 4
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_65 :
    m7hbbr_06ba_odBoxOk 4
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_66 :
    m7hbbr_06ba_odBoxOk 4
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_67 :
    m7hbbr_06ba_odBoxOk 4
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_68 :
    m7hbbr_06ba_odBoxOk 4
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_69 :
    m7hbbr_06ba_odBoxOk 4
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_70 :
    m7hbbr_06ba_odBoxOk 4
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_71 :
    m7hbbr_06ba_odBoxOk 4
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_72 :
    m7hbbr_06ba_odBoxOk 4
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_73 :
    m7hbbr_06ba_odBoxOk 4
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_74 :
    m7hbbr_06ba_odBoxOk 4
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_75 :
    m7hbbr_06ba_odBoxOk 4
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_76 :
    m7hbbr_06ba_odBoxOk 4
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_77 :
    m7hbbr_06ba_odBoxOk 4
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_78 :
    m7hbbr_06ba_odBoxOk 4
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_79 :
    m7hbbr_06ba_odBoxOk 4
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_80 :
    m7hbbr_06ba_odBoxOk 4
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_81 :
    m7hbbr_06ba_odBoxOk 4
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_82 :
    m7hbbr_06ba_odBoxOk 4
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_83 :
    m7hbbr_06ba_odBoxOk 4
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_84 :
    m7hbbr_06ba_odBoxOk 4
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_85 :
    m7hbbr_06ba_odBoxOk 4
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_86 :
    m7hbbr_06ba_odBoxOk 4
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_87 :
    m7hbbr_06ba_odBoxOk 4
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_88 :
    m7hbbr_06ba_odBoxOk 4
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_89 :
    m7hbbr_06ba_odBoxOk 4
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_90 :
    m7hbbr_06ba_odBoxOk 4
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_91 :
    m7hbbr_06ba_odBoxOk 4
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_92 :
    m7hbbr_06ba_odBoxOk 4
      ⟨581, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_93 :
    m7hbbr_06ba_odBoxOk 4
      ⟨589, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_94 :
    m7hbbr_06ba_odBoxOk 4
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_95 :
    m7hbbr_06ba_odBoxOk 4
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_96 :
    m7hbbr_06ba_odBoxOk 4
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_97 :
    m7hbbr_06ba_odBoxOk 4
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_98 :
    m7hbbr_06ba_odBoxOk 4
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_99 :
    m7hbbr_06ba_odBoxOk 4
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_100 :
    m7hbbr_06ba_odBoxOk 4
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_101 :
    m7hbbr_06ba_odBoxOk 4
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_102 :
    m7hbbr_06ba_odBoxOk 4
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_103 :
    m7hbbr_06ba_odBoxOk 4
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_104 :
    m7hbbr_06ba_odBoxOk 4
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_105 :
    m7hbbr_06ba_odBoxOk 4
      ⟨685, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_106 :
    m7hbbr_06ba_odBoxOk 4
      ⟨693, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_107 :
    m7hbbr_06ba_odBoxOk 4
      ⟨701, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_108 :
    m7hbbr_06ba_odBoxOk 4
      ⟨709, 717, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_109 :
    m7hbbr_06ba_odBoxOk 4
      ⟨717, 725, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_110 :
    m7hbbr_06ba_odBoxOk 4
      ⟨725, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_111 :
    m7hbbr_06ba_odBoxOk 4
      ⟨741, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_112 :
    m7hbbr_06ba_odBoxOk 4
      ⟨757, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_113 :
    m7hbbr_06ba_odBoxOk 4
      ⟨773, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_114 :
    m7hbbr_06ba_odBoxOk 4
      ⟨789, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_115 :
    m7hbbr_06ba_odBoxOk 4
      ⟨805, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_116 :
    m7hbbr_06ba_odBoxOk 4
      ⟨821, 837, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_117 :
    m7hbbr_06ba_odBoxOk 4
      ⟨837, 853, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_118 :
    m7hbbr_06ba_odBoxOk 4
      ⟨853, 869, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_119 :
    m7hbbr_06ba_odBoxOk 4
      ⟨869, 885, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_120 :
    m7hbbr_06ba_odBoxOk 4
      ⟨885, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_121 :
    m7hbbr_06ba_odBoxOk 4
      ⟨901, 917, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_122 :
    m7hbbr_06ba_odBoxOk 4
      ⟨917, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_123 :
    m7hbbr_06ba_odBoxOk 4
      ⟨933, 949, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_124 :
    m7hbbr_06ba_odBoxOk 4
      ⟨949, 981, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_125 :
    m7hbbr_06ba_odBoxOk 4
      ⟨981, 1013, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_126 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1013, 1045, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_127 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1045, 1077, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_128 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_129 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_130 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1141, 1173, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_131 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_132 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_133 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1237, 1269, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_134 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1269, 1301, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_135 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1301, 1333, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_136 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1333, 1365, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_137 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1365, 1397, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_138 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1397, 1461, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_139 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1461, 1525, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_140 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_141 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_142 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1653, 1717, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_143 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1717, 1781, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_144 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1781, 1845, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_145 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_146 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1909, 1973, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_147 :
    m7hbbr_06ba_odBoxOk 4
      ⟨1973, 2037, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_148 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2037, 2101, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_149 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2101, 2165, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_150 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2165, 2229, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_151 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2229, 2293, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_152 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2293, 2421, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_153 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2421, 2549, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_154 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2549, 2677, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_155 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2677, 2805, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_156 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2805, 2933, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_157 :
    m7hbbr_06ba_odBoxOk 4
      ⟨2933, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      453 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      5 1 (m7hbbr_06ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_59 <|
  hr
private theorem m7hbbr_06ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      885 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      453 64 (m7hbbr_06ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_119 <|
  hr
private theorem m7hbbr_06ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      885 64 m7hbbr_06ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od4_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_06ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 4
      48 1
      5 1 m7hbbr_06ba_od4_boxes = true :=
  m7hbbr_06ba_od4_ok_s0 <|
  m7hbbr_06ba_od4_ok_s1 <|
  m7hbbr_06ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
